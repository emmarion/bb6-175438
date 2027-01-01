(* A register's margin: the value it has in reserve, that every reading keeps it, and when it can grow in scale. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require frozen_contact token_tests.
From L3 Require Import frozen_word.
Import ListNotations.

Module margin_rate.
Import register_residue margin_range register_state register_head.
Local Open Scope Z_scope.
Definition keep k X := if isV k then 256*X else 32*X.
(* Use the mean of 1/r and 1/K at every reserve, with K = 2^29.
   It asks for at most 1/r at entry (r <= K) and at least 1/(2K)
   thereafter. A new row releases exactly 1/(2r(r+1)) of the width. *)
Definition dn (r:Z) := 536870912 + r.
Definition nu (r:Z) := 1073741824*r.
(* The rate of every register that comes back at the end of a level, a child's or its parent's. The child needs nearly all of it: its
   first marker is only known to be above capK, and 1024 X of width stand against 40 X - 32 X. *)
Definition entry : Z := 128.
Definition marginF r X k h q b s := fits s (k,h,q,b) /\ exists m,Mg s m /\ dn r*zl s<=nu r*(m-keep k X).
(* Nonnegative costs and positive range widths *)

Lemma keep_nn k X : 0<=X -> 0<=keep k X.
Proof. intro H. unfold keep. destruct (isV k);lia. Qed.
Lemma zl_pos s k h q b : fits s (k,h,q,b) -> 2*p4 q<=zl s /\ 0<p4 q.
Proof. destruct s as [[[j Hd] w] I]. intros (_ & _ & -> & _). pose proof (four_pos q). unfold zl. destruct Hd;lia. Qed.
(* A register whose value is known has a margin, if the value lies m inside its range. *)
Lemma born r X k Hd q V m : 1<=r<=16777216 -> Mg (k,Hd,q,V) m -> 33*zl (k,Hd,q,V)<=64*r*(m-keep k X) ->
 marginF r X k (length Hd) q (bres V) (k,Hd,q,V).
Proof.
 intros R M B. split;[repeat split;left;exact (conj (bres_lt V) eq_refl)|]. exists m. split;[exact M|].
 assert (0<zl (k,Hd,q,V)) by (unfold zl;pose proof (four_pos q);destruct Hd;lia). unfold dn,nu. nia.
Qed.
Lemma cut_cap r z M : 1<=r -> 0<z -> dn r*z<=nu r*M -> z<=1073741824*M.
Proof.
 unfold dn,nu. intros R P H. assert (0<r*(1073741824*M-z)) by nia. nia.
Qed.
(* What a margin says of the value: it lies m inside the range, and m is what is held back and at least the range over 2^30. *)
Lemma inside r X k h q b s : 1<=r -> 0<=X -> marginF r X k h q b s -> exists Hd I m,let z:=zl (k,Hd,q,I) in
 s=(k,Hd,q,I) /\ length Hd=h /\ bokP b (bres I) /\ Mg (k,Hd,q,I) m /\ (0<p4 q /\ 2*p4 q<=z<=1073741824*(m-keep k X)) /\ dn r*z<=nu r*(m-keep k X) /\ 0<=keep k X.
Proof.
 intros R A (F & m & M & B). destruct (zl_pos _ _ _ _ _ F) as (L & P). pose proof (cut_cap r (zl s) _ R ltac:(lia) B) as Cap.
 destruct s as [[[j Hd] w] I]. destruct F as (-> & Len & -> & D). exists Hd,I,m. exact (conj eq_refl (conj Len (conj D (conj M (conj (conj P (conj L Cap)) (conj B (keep_nn k X A))))))).
Qed.
(* The head carries one high digit. Adding that digit to the signed
   value puts every endpoint in the same interval, at distance at
   least 2*4^q/4^15 from the reserved part. *)
Lemma margin_window r X k h q b s :
 1<=r -> 0<=X -> marginF r X k h q b s ->
 exists Hd I,s=(k,Hd,q,I) /\ length Hd=h /\ hok Hd=true /\
  -4*p4 q<I<4*p4 q /\ 2*p4 q<=1073741824*(I+hv Hd*p4 (S q)-keep k X).
Proof.
 intros R A F. destruct (inside r X k h q b s R A F) as (Hd & I & m & -> & Len & _ & M & (P & L) & _ & K). exists Hd,I. split;[reflexivity|]. split;[exact Len|].
 destruct Hd as [|d [|a ds]];cbn [Mg hok hv] in *;[| |contradiction].
 - split;[reflexivity|]. lia.
 - destruct M as (D & M). split;[apply Nat.leb_le;exact D|]. rewrite register_size.fourS.
   assert (0<=Z.of_nat d*(4*p4 q)<=4*p4 q) by nia. lia.
Qed.
(* one step at the same reserve: the form every law `margin r .. s -> exists d, .. /\ margin r .. d` ends with *)
Lemma lin a b r z z' M M' : 1<=r -> 0<a -> 0<=b -> a*z'=b*z -> b*M<=a*M' -> dn r*z<=nu r*M -> dn r*z'<=nu r*M'.
Proof.
 intros R A B E L H. assert (N:0<=nu r) by (unfold nu;lia). apply (Z.mul_le_mono_pos_l _ _ a A).
 replace (a*(dn r*z')) with (b*(dn r*z)) by (replace (a*(dn r*z')) with (dn r*(a*z')) by ring;rewrite E;ring).
 refine (Z.le_trans _ (b*(nu r*M)) _ _ _);[apply Z.mul_le_mono_nonneg_l;lia|].
 replace (b*(nu r*M)) with (nu r*(b*M)) by ring. replace (a*(nu r*M')) with (nu r*(a*M')) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.

(* the change of row: one step of the rate pays for the larger reserve Y *)
Lemma lift_paid r X Y k h q b s : 1<=r -> 0<=X -> r*(r+1)*(256*Y)<=p4 q -> 0<=Y ->
 marginF r X k h q b s -> marginF (r+1) Y k h q b s.
Proof.
 intros R X0 L Y0 (F & m & M & H). split;[exact F|]. exists m. split;[exact M|].
 destruct (zl_pos _ _ _ _ _ F) as (Z1 & Z2). pose proof (keep_nn k X X0) as U.
 assert (V:r*(r+1)*keep k Y<=r*(r+1)*(256*Y)) by (apply Z.mul_le_mono_nonneg_l;[nia|unfold keep;destruct (isV k);lia]).
 assert (H1:2*r*(r+1)*keep k Y<=zl s) by lia. clear - R U H H1. unfold dn,nu in *. nia.
Qed.
(* A margin may always be stated with a larger reserve. *)
Lemma weaken r r' X k h q b s : 1<=r<=r' -> marginF r X k h q b s -> marginF r' X k h q b s.
Proof.
 intros R (F & m & M & H). split;[exact F|]. exists m. split;[exact M|].
 destruct (zl_pos _ _ _ _ _ F) as (Z1 & Z2). pose proof (cut_cap r (zl s) _ ltac:(lia) ltac:(lia) H) as V.
 unfold dn,nu in *. set (z:=zl s) in *. set (v:=m-keep k X) in *. clearbody z v.
 assert (0<=(r'-r)*(1073741824*v-z)) by nia. nia.
Qed.
(* A margin that holds back more is stronger. *)
Lemma smaller r X Y k h q b s : 0<=r -> Y<=X -> marginF r X k h q b s -> marginF r Y k h q b s.
Proof.
 intros R L (F & m & M & B). split;[exact F|]. exists m. split;[exact M|]. refine (Z.le_trans _ _ _ B _).
 apply Z.mul_le_mono_nonneg_l;[unfold nu;lia|]. unfold keep. destruct (isV k);lia.
Qed.
End margin_rate.

Module margin_law.
Import register_residue margin_range register_state token_formula token_tests register_head margin_small reading_table reading_step frozen_word
 frozen_contact_table frozen_contact.
Local Open Scope Z_scope.
Notation keep := margin_rate.keep.
Definition margin r X k h q b s := margin_rate.marginF r X k h q b s.

Local Open Scope nat_scope.
Local Opaque BQ.
(* A margin opened: the register, its value m and the two bounds. The margin alone pays for a row of any length: a short row costs
   less than the reserve, and the range of a long one is far larger than its cost. Two margins fit into the range, so it has two cells. *)
Lemma open_any r X k h q b s : (1<=r)%Z -> (256<=X)%Z -> margin r X k h q b s ->
 exists Hd I m,s=(k,Hd,q,I) /\ length Hd=h /\ bokP b (bres I) /\ Mg (k,Hd,q,I) m /\ 2<=q /\ (BQ q<=m)%Z /\ (margin_rate.dn r*zl (k,Hd,q,I)<=margin_rate.nu r*(m-keep k X))%Z.
Proof.
 intros R A F. destruct (margin_rate.inside r X k h q b s R ltac:(lia) F) as (Hd & I & m & -> & Len & H & M & (P & L & Cap) & B & _).
 assert (K:(32*X<=keep k X)%Z) by (unfold margin_rate.keep;destruct (isV k);lia).
 assert (W:(2*m<=4*p4 q)%Z) by (destruct Hd as [|d [|a ds]];cbn [Mg] in M;[lia|lia|contradiction]).
 exists Hd,I,m. do 4 (split;[first [reflexivity|assumption]|]). split;[|split;[|exact B]].
 - destruct q as [|[|q]];[change (p4 0) with 1%Z in W|change (p4 1) with 4%Z in W|];lia.
 - destruct (le_lt_dec 21 q) as [Q|Q];[pose proof (BQ_small q Q)|rewrite BQ_lin];lia.
Qed.
(* A missed visit consumes four times the deficit plus twelve. The rest
   keeps the residue of the gap. *)
Lemma gap_res (g:N) (x:Z) : (0<=Z.of_N g-4*x-12)%Z -> register_residue.rN (Z.to_N (Z.of_N g-4*x-12))=register_residue.rN g.
Proof.
 intro H. unfold register_residue.rN. f_equal. apply N2Z.inj. rewrite !N2Z.inj_mod,Z2N.id by lia.
 replace (Z.of_N g-4*x-12)%Z with (Z.of_N g+(-x-3)*4)%Z by lia. apply Z_mod_plus_full.
Qed.
Local Open Scope Z_scope.
Theorem gap_m4a ka i j : (3 <= ka)%nat -> 0 <= expZ i j -> (tokJ ka i j - 2) mod 4 = 1.
Proof.
  intros K He. pose proof (token_window.tokJ_m12 ka i j K ltac:(unfold expZ in He; lia)) as H.
  replace (tokJ ka i j - 2) with (1 + (3 * (tokJ ka i j / 12) + 2) * 4) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma shift_m4 X d : (X - 4 * d - 12) mod 4 = X mod 4.
Proof. replace (X - 4 * d - 12) with (X + (- d - 3) * 4) by ring. apply Z.mod_add. lia. Qed.
Theorem gap_m4b ka i j : (3 <= ka)%nat -> 0 <= expZ i j -> ((14 - tokJ ka i j) / 3) mod 4 = 1.
Proof.
  intros K He. pose proof (token_window.tokJ_m12 ka i j K ltac:(unfold expZ in He; lia)) as H.
  replace (14 - tokJ ka i j) with ((1 + (- (tokJ ka i j / 12)) * 4) * 3) by lia. rewrite Z.div_mul by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
Local Open Scope nat_scope.
Local Opaque BQ.
(* A register that keeps its margin keeps it over every word: one step appends `more` digits, so value, range and margin grow by the same factor. *)
(* the residue of the next register *)
Definition restOf (e : row) (g : N) := if turn e then match more e with 0 => 4 + rN g mod 2 | _ => rN g end else rN g.
Lemma res4 V g : ((V + Z.of_N g) mod 4 = 0)%Z -> bres V = rN g.
Proof. unfold bres, rN. intro H. lia. Qed.
Lemma rN_lt g : rN g < 4.
Proof. unfold rN. pose proof (N.mod_lt g 4 ltac:(lia)). lia. Qed.
Lemma read_zl e k Hd q Iv g : 2 <= q -> hok Hd = true -> (zl (next e (k, Hd, q, Iv) g) * (if turn e then 2 else 1) = p4 (more e) * zl (k, Hd, q, Iv))%Z.
Proof.
  intros Q2 HH. pose proof (p4_pred (more e + q) ltac:(lia)) as S. rewrite p4plus in S.
  unfold next, zl. destruct Hd as [|hd [|? ?]]; [| |discriminate HH]; destruct (turn e); rewrite ?p4plus; lia.
Qed.
Lemma read_rest e I g :
  (if turn e then 2 <= more e /\ (plus e mod 8 = 0)%Z \/ more e = 0 /\ bres I = 1 /\ plus e = 3%Z else ((p4 (more e) * Z.of_nat (bres I) - plus e) mod 4 = 0)%Z) ->
  forall w, bokP (restOf e g) (bres (valueOf e (8 * w) I (Z.of_N g))).
Proof.
  intros F w. destruct (bres_spec I) as (d & Ed & _). pose proof (rN_lt g) as RL. unfold restOf, valueOf. destruct (turn e).
  - destruct F as [[M P]|(M & B1 & P)].
    + destruct (more e) as [|[|n]]; [lia|lia|]. left. split; [exact RL|]. apply res4. rewrite !fourS, <- !Z.mul_assoc. set (T := (p4 n * (8 * w - I))%Z). lia.
    + rewrite M, P, p4_0. replace (1 * (8 * w - I) + 3)%Z with (- I + 3 + 8 * w)%Z by ring. apply par_aux; [exact B1|lia].
  - left. split; [exact RL|]. apply res4. set (b := Z.of_nat (bres I)) in *.
    replace (p4 (more e) * I)%Z with (- (p4 (more e) * d) * 4 - p4 (more e) * b)%Z by (replace I with (- (4 * d + b))%Z by lia; ring). lia.
Qed.
(* the margin grows with the value; a turn halves it, because the range has half the width.  g : the gap, a : a bound for the constant of the row *)
Lemma next_Mg e k Hd q Iv m a g : 2 <= q -> (400 <= m)%Z -> (-256 <= plus e <= 152)%Z -> (Z.abs (plus e) + 2 <= half e * a)%Z -> (0 <= g)%Z -> Mg (k, Hd, q, Iv) m ->
  Mg (next e (k, Hd, q, Iv) g) (p4 (more e) * m / half e - g - a)%Z.
Proof.
  intros Q2 M4 PL PA G M. pose proof (four_pos (more e)) as PP. pose proof (four_pos q) as QP. unfold next, half in *. set (P := p4 (more e)) in *.
  assert (K : forall a b, (a <= b)%Z -> (P * a <= P * b)%Z) by (intros; apply Z.mul_le_mono_nonneg_l; lia).
  pose proof (K _ _ M4) as K4. destruct (turn e); destruct Hd as [|hd [|? ?]]; cbn [Mg] in M; try contradiction; cbn [Mg]; unfold zl; rewrite ?Z.div_1_r.
  - pose proof (p4_pred (more e + q) ltac:(lia)) as S. rewrite p4plus in S. fold P in S.
    destruct M as [[A B]|[A B]]; pose proof (K _ _ A); pose proof (K _ _ B).
    + rewrite (proj2 (Z.ltb_ge _ 0)) by lia. cbn [Mg]. lia.
    + rewrite (proj2 (Z.ltb_lt _ 0)) by lia. cbn [Mg]. lia.
  - rewrite p4plus. fold P. destruct M as [Hh [A B]]. pose proof (K _ _ A). pose proof (K _ _ B). assert (E : hd = 0 \/ hd = 1) by lia. destruct E as [-> | ->]; [left|right]; lia.
  - rewrite p4plus. fold P. destruct M as [[A B]|[A B]]; pose proof (K _ _ A); pose proof (K _ _ B); [left|right]; lia.
  - rewrite p4plus. fold P. destruct M as [Hh [A B]]. pose proof (K _ _ A). pose proof (K _ _ B). split; [exact Hh|]. lia.
Qed.
(* A register in the lower half of its range, with head digit 0 if it has one, stays there: a turn exchanges the two. *)
Definition lower (s : sst) : Prop := let '(k, Hd, q, Iv) := s in match Hd with [] => (Iv <= 2 * p4 q)%Z | h :: _ => h = 0 end.
Lemma next_low e k Hd q Iv m a g : (400 <= m)%Z -> (-256 <= plus e <= 152)%Z -> (0 <= g)%Z -> Mg (k, Hd, q, Iv) m ->
  lower (k, Hd, q, Iv) -> Mg (next e (k, Hd, q, Iv) g) a -> lower (next e (k, Hd, q, Iv) g).
Proof.
  intros M4 PL G M L Ma. pose proof (four_pos (more e)) as PP. unfold next, lower in *. set (P := p4 (more e)) in *.
  assert (K : forall a b, (a <= b)%Z -> (P * a <= P * b)%Z) by (intros; apply Z.mul_le_mono_nonneg_l; lia).
  pose proof (K _ _ M4) as K4. destruct (turn e), Hd as [|hd [|? ?]]; cbn [Mg] in M; try contradiction; [| |rewrite p4plus; fold P|exact L].
  - assert (B : (m <= Iv <= 2 * p4 q - m)%Z) by lia. pose proof (K _ _ (proj2 B)). unfold zl. rewrite (proj2 (Z.ltb_ge _ 0)) by lia. reflexivity.
  - subst hd. pose proof (K _ _ (proj1 (proj2 M))). unfold zl. rewrite p4plus. fold P. lia.
  - assert (B : (m <= Iv <= 2 * p4 q - m)%Z) by lia. pose proof (K _ _ (proj2 B)). lia.
Qed.
Theorem next_margin r X e k Hd q Iv m a g c : (1 <= r)%Z -> 2 <= q -> (400 <= m)%Z -> (-256 <= plus e <= 152)%Z -> (Z.abs (plus e) + 2 <= half e * a)%Z -> (0 <= g)%Z ->
  (half e * (kp (kind e) * X + g + a) + (half e - 1) <= p4 (more e) * kp k * X)%Z -> Mg (k, Hd, q, Iv) m ->
  (margin_rate.dn r * zl (k, Hd, q, Iv) <= margin_rate.nu r * (m - margin_rate.keep k X))%Z -> (forall w, bokP c (bres (valueOf e (8 * w) Iv g))) ->
  margin r X (kind e) (headOf e (length Hd)) (sizeOf e (length Hd) q) c (next e (k, Hd, q, Iv) g) /\ (lower (k, Hd, q, Iv) -> lower (next e (k, Hd, q, Iv) g)).
Proof.
  intros R Q2 M4 PL PA G U M D F. pose proof (Mg_hok _ _ _ _ _ M) as HH. pose proof (next_Mg _ _ _ _ _ _ _ _ Q2 M4 PL PA G M) as N.
  split; [|intro L; exact (next_low e k Hd q Iv m _ g M4 PL G M L N)]. split; [exact (row_fits e k Hd q Iv g c Q2 HH F)|]. exists (p4 (more e) * m / half e - g - a)%Z.
  split; [exact N|]. pose proof (four_pos (more e)).
  refine (margin_rate.lin (half e) (p4 (more e)) r _ _ _ _ R _ _ _ _ D);
    [unfold half; destruct (turn e); lia|lia|pose proof (read_zl e k Hd q Iv g Q2 HH); unfold half; lia|].
  assert (KP : forall k0, margin_rate.keep k0 X = (kp k0 * X)%Z) by (intro k0; unfold margin_rate.keep, kp; destruct (isV k0); reflexivity).
  rewrite !KP. unfold half in *. destruct (turn e); rewrite ?Z.div_1_r; lia.
Qed.
(* A register with a margin reads every word for which the table has a row, as soon as the gap behind it has the blanks of that row: six at most. *)
Theorem read_margin r X k h q b s w g : (1 <= r)%Z -> (256 <= X)%Z -> margin r X k h q b s -> (Z.of_N g + 300 <= 96 * X)%Z ->
  exists c, bokP b c /\ forall e, reads k w c = Some e -> (fee k w c <= Z.of_N g)%Z ->
  exists d, Read s w g d /\ margin r X (kind e) (headOf e h) (sizeOf e h q) (restOf e g) d /\ (lower s -> lower d).
Proof.
  intros R A F U. destruct (open_any _ _ _ _ _ _ _ R A F) as (Hd & Iv & m & -> & LH & J & M & Q2 & B & D).
  exists (bres Iv). split; [exact J|]. intros e H G. pose proof (bres_lt Iv) as Hb. pose proof (BQ_ge q) as BG.
  destruct (row_fact _ _ _ _ Hb H) as (PL & M3 & T). pose proof (asks k w _ Hb) as (_ & Lo).
  exists (next e (k, Hd, q, Iv) (Z.of_N g)). subst h. split.
  - apply (read_ok k Hd q Iv w g e H). pose proof (fourS q). unfold Room. split; [exact G|]. destruct Hd as [|hd [|? ?]]; cbn [Mg length] in *; [| |contradiction];
      (split; [|split; [intros _; exact Q2|intros _]]); try lia; destruct M as [Hh M]; assert (hd = 0 \/ hd = 1) as [-> | ->] by lia; lia.
  - apply (next_margin r X e k Hd q Iv m 299); try assumption; try lia.
    + unfold half. destruct (turn e); lia.
    + unfold half. destruct (turn e); destruct T as (? & T); [destruct T as (_ & T & _)|destruct T as (T & _)]; pose proof (Z.mul_le_mono_nonneg_r _ _ X ltac:(lia) T); lia.
    + apply read_rest. destruct (turn e); apply T.
Qed.
Local Transparent BQ.
Local Opaque BQ.
(* One step of a register with its margin, for every reserve r >= 1, in front of at least six blanks.
   read_low : the residue is known;  marker_low : a marker, whatever the residue is. *)
(* the step when the residue is known, as a function of the four numbers that describe a register *)
Definition after (K : skel) (w : word) (g : N) : option skel :=
  let '(k, h, q, b) := K in
  match reads k w b with Some e => Some (kind e, headOf e h, sizeOf e h q, restOf e g) | None => None end.
Theorem read_low r X k h q b s w g k' h' q' b' : (1 <= r)%Z -> (256 <= X)%Z -> b < 4 -> margin r X k h q b s ->
  (6 <= Z.of_N g <= 64 * X)%Z -> after (k, h, q, b) w g = Some (k', h', q', b') -> exists d, Read s w g d /\ margin r X k' h' q' b' d /\ (lower s -> lower d).
Proof.
  intros R A B F [L U] T. destruct (read_margin r X k h q b s w g R A F ltac:(lia)) as (c & J & K).
  assert (c = b) as -> by (unfold bokP in J; lia). unfold after in T. destruct (reads k w b) as [e|]; [|discriminate T].
  injection T as <- <- <- <-. exact (K e eq_refl (Z.le_trans _ _ _ (proj2 (proj1 (asks k w b B))) L)).
Qed.
Theorem marker_low r X k h q b s g : (1 <= r)%Z -> (256 <= X)%Z -> k <> KV -> margin r X k h q b s -> (6 <= Z.of_N g <= 64 * X)%Z ->
  exists d, Read s Mark g d /\ margin r X k h (S q) (rN g) d /\ (lower s -> lower d).
Proof.
  intros R A K F [L U]. destruct (read_margin r X k h q b s Mark g R A F ltac:(lia)) as (c & J & C).
  assert (Hc : c < 4) by (unfold bokP in J; lia). pose proof (asks k Mark c Hc) as ((_ & Fe) & _).
  destruct k; [| |contradiction]; destruct c as [|[|[|[|c]]]]; try (exfalso; lia); exact (C _ eq_refl ltac:(lia)).
Qed.
(* in the middle of its range the register reads any marker, and its value moves by the marker *)
Lemma mark_K1 q I g : (24 <= I <= 4 * p4 q - 12)%Z -> (6 <= Z.of_N g)%Z ->
  exists c, (4 <= c <= 28)%Z /\ (c mod 4 = 0)%Z /\ Read (K1, [0], q, I) Mark g (K1, [0], S q, (4 * I + c - Z.of_N g)%Z).
Proof.
  intros B G. pose proof (bres_lt I) as Hb. pose proof (asks K1 Mark _ Hb) as (Fe & Lo). pose proof (four_pos q). pose proof (fourS q).
  assert (T : exists c, reads K1 Mark (bres I) = Some (Row K1 false 1 c) /\ (4 <= c <= 28)%Z /\ (c mod 4 = 0)%Z)
    by (destruct (bres I) as [|[|[|b]]]; eexists; (split; [reflexivity|]); (split; [lia|reflexivity])).
  destruct T as (c & T & C & D). exists c. split; [exact C|]. split; [exact D|]. apply (read_ok K1 [0] q I Mark g _ T).
  unfold Room. cbn [turn plus length]. split; [lia|]. split; [lia|]. split; [discriminate|lia].
Qed.
Fixpoint endRes (b : nat) (gs : list N) : nat := match gs with [] => b | g :: t => endRes (rN g) t end.
Lemma endRes_app gs hs : forall b, endRes b (gs ++ hs) = endRes (endRes b gs) hs.
Proof. induction gs as [|a gs IH]; intro b; [reflexivity|]. exact (IH _). Qed.
Lemma endRes_snoc gs g b : endRes b (gs ++ [g]) = rN g.
Proof. exact (endRes_app gs [g] b). Qed.
(* a whole train *)
Theorem train_low r X k h gs : (1 <= r)%Z -> (256 <= X)%Z -> k <> KV -> Forall (fun g => (6 <= Z.of_N g <= 64 * X)%Z) gs ->
  forall q b s, margin r X k h q b s -> exists d, Train s gs d /\ margin r X k h (q + length gs) (endRes b gs) d /\ (lower s -> lower d).
Proof.
  intros R A K U. induction U as [|g gs G U IH]; intros q b s M; cbn [length endRes].
  - exists s. rewrite Nat.add_0_r. exact (conj (train_nil s) (conj M (fun L => L))).
  - destruct (marker_low r X k h q b s g R A K M G) as (a & E & Ma & La).
    destruct (IH (S q) (rN g) a Ma) as (d & T & Md & Ld). exists d. split; [exact (train_cons _ _ _ _ _ E T)|].
    rewrite <- Nat.add_succ_comm. exact (conj Md (fun L => Ld (La L))).
Qed.
Theorem contact_margin r X t h q b s N c :
 (1<=r)%Z -> (256<=X)%Z -> margin r X (sourceK t) h q b s ->
 8<=N ->
 (Z.of_nat N+(if isV (sourceK t) then 0 else 40)<=(if isV (sourceK t) then 64 else 32)*X)%Z ->
 contactResidue t b c (Z.of_nat N) ->
 exists a, prepared t N s a /\ margin r X (kind (contact t)) (headOf (contact t) h) (sizeOf (contact t) h q) c a /\ (lower s -> lower a).
Proof.
 intros R A F L U C.
 destruct (open_any _ _ _ _ _ _ _ R A F) as (Hd & I & m & -> & <- & J & M & Q & B & D). pose proof (BQ_ge q).
 exists (next (contact t) (sourceK t,Hd,q,I) (Z.of_nat N)). split.
 - exists Hd,q,I,m. repeat (split;[first [reflexivity|lia|exact M|exact (proj1 (C I J))]|]). exact L.
 - refine (next_margin r X (contact t) _ Hd q I m 39 _ c R Q _ _ _ _ _ M D (proj2 (C I J)));
     destruct t; unfold half; cbn [contact turn more plus kind kp sourceK isV] in *; rewrite ?p4_0, ?p4_1; lia.
Qed.
Definition reads_word s p g a :=
 StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (fzcl p+N.to_nat g+6) a.
Definition Bword p g (r:side) := fzB (2*p+3) ([S0]^^(N.to_nat g) *> r).
Definition BRead s p g a := StepOKL s (Bword p g) (fzcl (2*p+3)+N.to_nat g+6) a.
End margin_law.
