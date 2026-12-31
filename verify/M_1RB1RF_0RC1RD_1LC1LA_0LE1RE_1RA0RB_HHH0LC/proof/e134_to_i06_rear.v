(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand e107_to_e472_return e111_conv_to_int e17_to_e54_endl e83_to_e105_model.
From L3 Require Import e126_to_e402_gate e131_to_f79_base e93_to_e191_boundary.
From L3 Require lin3e131_frzt1 lin3e131_tgw lin3e108_l1s lin3e134_pat.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xs6_rel.
Import lin3e105_skel lin3e111_marg lin3e123_tg lin3e93_sweep lin3e82_word.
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
Lemma zl_pos s K : fits s K -> 2*p4 (qK K)<=zl s /\ 0<p4 (qK K).
Proof. intro F. rewrite (zl_fits _ _ F). split;[exact (zlK_ge K)|]. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma marginF_low r X k h q b s : r<=536870912 ->
 fits s (k,h,q,b) /\ (exists m,Mg s m /\ zl s<=r*(m-keep k X)) -> marginF r X k h q b s.
Proof.
 intros R (F & m & M & B). split;[exact F|]. exists m. split;[exact M|].
 destruct (zl_pos _ _ F) as (Z1 & Z2). unfold dn,nu. nia.
Qed.
Lemma cut_cap r z M : 1<=r -> 0<z -> dn r*z<=nu r*M -> z<=1073741824*M.
Proof.
 unfold dn,nu. intros R P H. assert (0<r*(1073741824*M-z)) by nia. nia.
Qed.
(* The head carries one high digit. Adding that digit to the signed
   value puts every endpoint in the same interval, at distance at
   least 2*4^q/4^15 from the reserved part. *)
Lemma margin_window r X k h q b s :
 1<=r -> 0<=X -> marginF r X k h q b s ->
 exists Hd I,s=(k,Hd,q,I) /\ length Hd=h /\ hok Hd=true /\
  -4*p4 q<I<4*p4 q /\ 2*p4 q<=1073741824*(I+hv Hd*p4 (S q)-keep k X).
Proof.
 intros R A (F & m & M & B). destruct (zl_pos _ _ F) as (L & P). cbn [qK] in L,P.
 pose proof (cut_cap r (zl s) _ R ltac:(lia) B) as Cap.
 pose proof (keep_nn k X A). assert (0<m) by lia.
 destruct s as [[[j Hd] w] I]. destruct F as (-> & Len & -> & _).
 exists Hd,I. split;[reflexivity|]. split;[exact Len|].
 destruct Hd as [|d [|a ds]];cbn [Mg hok hv] in *;[| |contradiction].
 - split;[reflexivity|]. lia.
 - destruct M as (D & M). split;[apply Nat.leb_le;exact D|]. rewrite lin3e93_sweep.fourS.
   assert (0<=Z.of_nat d*(4*p4 q)<=4*p4 q) by nia. lia.
Qed.
(* Half of this distance pays four times the price at size q-16.
   The other half pays the linear cost of ending the register. *)
Lemma reserve_value X k q v : 0<=X -> (21<=q)%nat ->
 2*p4 q<=1073741824*(v-keep k X) ->
 32*X+4*p4 (q-16)+12*Z.of_nat q+12<=v.
Proof.
 intros A Q H. pose proof (BQ_small q Q) as B.
 pose proof (BQ_ge q).
 assert (E:p4 q=4294967296*p4 (q-16)).
 { rewrite !p4_eq. change 4294967296 with (4^16). rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 unfold keep in H. destruct (isV k);lia.
Qed.
(* one step at the same reserve: the form every law `margin r .. s -> exists d, .. /\ margin r .. d` ends with *)
Lemma lin a b r z z' M M' : 1<=r -> 0<a -> 0<=b -> a*z'=b*z -> b*M<=a*M' -> dn r*z<=nu r*M -> dn r*z'<=nu r*M'.
Proof.
 intros R A B E L H. assert (N:0<=nu r) by (unfold nu;lia). apply (Z.mul_le_mono_pos_l _ _ a A).
 replace (a*(dn r*z')) with (b*(dn r*z)) by (replace (a*(dn r*z')) with (dn r*(a*z')) by ring;rewrite E;ring).
 refine (Z.le_trans _ (b*(nu r*M)) _ _ _);[apply Z.mul_le_mono_nonneg_l;lia|].
 replace (b*(nu r*M)) with (nu r*(b*M)) by ring. replace (a*(nu r*M')) with (nu r*(a*M')) by ring. apply Z.mul_le_mono_nonneg_l;lia.
Qed.

(* the change of row, any reserve *)
(* The lift by one costs r(r+1). *)
Lemma room_value r a q : 1<=r<=536870912 -> (a+34<=q)%nat -> r*(r+1)*(256*p4 a)<=p4 q.
Proof.
 intros R L. rewrite !p4_eq. assert (U:r*(r+1)*256<=4^34) by (change (4^34) with 295147905179352825856;nia).
 replace (r*(r+1)*(256*4^Z.of_nat a)) with (r*(r+1)*256*4^Z.of_nat a) by ring.
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ (Z.pow_nonneg 4 _ ltac:(lia)) U) _).
 rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
(* A size P has room for r = P in an eighth of its cells. *)
Lemma size_value (P Q q:nat) : (128<=P)%nat -> (Q+P/8<=q)%nat -> Z.of_nat P*(Z.of_nat P+1)*(256*p4 Q)<=p4 q.
Proof.
 intros L Room. pose proof (Nat.div_mod_eq P 8) as D. pose proof (Nat.mod_upper_bound P 8 ltac:(lia)) as M.
 set (n:=(P/8)%nat) in *. assert (N:(16<=n)%nat) by lia. clearbody n.
 assert (G:(8*Z.of_nat n+8)*(8*Z.of_nat n+8)*256<=4^Z.of_nat n).
 { clear - N. induction N as [|n N IH];[change (4^Z.of_nat 16) with 4294967296;lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. nia. }
 assert (U:Z.of_nat P*(Z.of_nat P+1)*256<=4^Z.of_nat n).
 { refine (Z.le_trans _ _ _ _ G). apply Z.mul_le_mono_nonneg_r;[lia|]. apply Z.mul_le_mono_nonneg;lia. }
 rewrite !p4_eq. replace (Z.of_nat P*(Z.of_nat P+1)*(256*4^Z.of_nat Q)) with (Z.of_nat P*(Z.of_nat P+1)*256*4^Z.of_nat Q) by ring.
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_r _ _ _ (Z.pow_nonneg 4 _ ltac:(lia)) U) _).
 rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Lemma margin_change r z m u v : 1<=r -> 0<=u ->
 2*r*(r+1)*v<=z ->
 dn r*z<=nu r*(m-u) -> dn (r+1)*z<=nu (r+1)*(m-v).
Proof.
 intros R U H F. unfold dn,nu in *.
 nia.
Qed.
(* The margin alone pays for a row of any length: a short row costs
   less than the reserve, and the range of a long one is far larger
   than its cost. Two margins fit into the range, so it has two cells. *)
Lemma boundsF r X k h q b s : 1<=r -> 256<=X -> marginF r X k h q b s ->
 exists m,Mg s m /\ (2<=q)%nat /\ BQ q<=m /\ dn r*zl s<=nu r*(m-keep k X).
Proof.
 intros R A (F & m & M & B). exists m. split;[exact M|].
 destruct (zl_pos _ _ F) as (L & P). cbn [qK] in L,P.
 pose proof (cut_cap r (zl s) _ R ltac:(lia) B) as Cap.
 assert (K:32*X<=keep k X) by (unfold keep;destruct (isV k);lia).
 split;[|split;[|exact B]].
 - assert (W:2*m<=4*p4 q).
   { destruct s as [[[j Hd] w] I], F as (_ & _ & -> & _).
     destruct Hd as [|d [|a ds]];cbn [Mg] in M;[lia|lia|contradiction]. }
   destruct q as [|[|q]];[change (p4 0) with 1 in W|change (p4 1) with 4 in W|];lia.
 - destruct (le_lt_dec 21 q) as [Q|Q].
   + pose proof (BQ_small q Q). lia.
   + unfold BQ,passesZ. lia.
Qed.
Lemma lift_paid r X Y k h q b s : 1<=r -> 0<=X -> r*(r+1)*(256*Y)<=p4 q -> 0<=Y ->
 marginF r X k h q b s -> marginF (r+1) Y k h q b s.
Proof.
 intros R X0 L Y0 (F & m & M & H). split;[exact F|]. exists m. split;[exact M|].
 destruct (zl_pos _ _ F) as (Z1 & Z2). cbn [qK] in Z1,Z2.
 assert (U:r*(r+1)*keep k Y<=r*(r+1)*(256*Y))
   by (apply Z.mul_le_mono_nonneg_l;[nia|unfold keep;destruct (isV k);lia]).
 refine (margin_change r (zl s) m _ _ R (keep_nn k X X0) _ H). lia.
Qed.
(* A margin may always be stated with a larger reserve. *)
Lemma weaken r r' X k h q b s : 1<=r<=r' -> marginF r X k h q b s -> marginF r' X k h q b s.
Proof.
 intros R (F & m & M & H). split;[exact F|]. exists m. split;[exact M|].
 destruct (zl_pos _ _ F) as (Z1 & Z2). pose proof (cut_cap r (zl s) _ ltac:(lia) ltac:(lia) H) as V.
 unfold dn,nu in *. set (z:=zl s) in *. set (v:=m-keep k X) in *. clearbody z v.
 assert (0<=(r'-r)*(1073741824*v-z)) by nia. nia.
Qed.
End lin3xs6_rel.

Module lin3e714_reserve.
Import lin3e105_skel lin3e111_marg lin3e93_sweep.
Notation keep := lin3xs6_rel.keep.
Definition margin r X k h q b s := lin3xs6_rel.marginF r X k h q b s.

Lemma lift_reserve r X a k h q b s : 1<=r<=536870912 -> 0<=X -> (a+34<=q)%nat ->
 margin r X k h q b s -> margin (r+1) (p4 a) k h q b s.
Proof.
 intros R X0 L. apply (lin3xs6_rel.lift_paid r X (p4 a) k h q b s (proj1 R) X0 (lin3xs6_rel.room_value r a q R L)).
 rewrite p4_eq. apply Z.pow_nonneg. lia.
Qed.
(* The register of a row of size P: its reserve is the size itself. So no
   statement about rows carries a number for it, and the way to the next
   size asks only for width. *)
Definition sized (P:nat) := margin (Z.of_nat P) (p4 P).
Lemma to_size r P k h q b s : 1<=r<=Z.of_nat P -> margin r (p4 P) k h q b s -> sized P k h q b s.
Proof. exact (lin3xs6_rel.weaken r (Z.of_nat P) (p4 P) k h q b s). Qed.
Lemma next_size (P Q:nat) k h q b s : (128<=P<Q)%nat -> (Q+P/8<=q)%nat -> sized P k h q b s -> sized Q k h q b s.
Proof.
 intros L Room H. assert (N:forall a,0<=p4 a) by (intro a;rewrite p4_eq;apply Z.pow_nonneg;lia).
 apply (lin3xs6_rel.weaken (Z.of_nat P+1));[clear - L;lia|].
 refine (lin3xs6_rel.lift_paid _ _ _ k h q b s _ (N P) (lin3xs6_rel.size_value P Q q (proj1 L) Room) (N Q) H). clear - L;lia.
Qed.
(* a margin opened: the register, its value m and the two bounds *)
Local Open Scope nat_scope.
Local Opaque BQ.
Lemma open_any r X k h q b s : (1<=r)%Z -> (256<=X)%Z -> margin r X k h q b s ->
 exists Hd I m,s=(k,Hd,q,I) /\ length Hd=h /\ bokP b (bres I) /\ Mg (k,Hd,q,I) m /\ 2<=q /\ (BQ q<=m)%Z /\ (lin3xs6_rel.dn r*zl (k,Hd,q,I)<=lin3xs6_rel.nu r*(m-keep k X))%Z.
Proof.
 intros R A F. destruct (lin3xs6_rel.boundsF r X k h q b s R A F) as (m & M & Q2 & B & D).
 destruct F as (F & _). destruct s as [[[j Hd] v] I]. pose proof F as (-> & L & -> & H).
 exists Hd,I,m. repeat (split;[first [reflexivity|assumption]|]). exact D.
Qed.
(* A missed visit consumes four times the deficit plus twelve. The rest
   keeps the residue of the gap. *)
Lemma gap_res (g:N) (x:Z) : (0<=Z.of_N g-4*x-12)%Z -> lin3e105_skel.rN (Z.to_N (Z.of_N g-4*x-12))=lin3e105_skel.rN g.
Proof.
 intro H. unfold lin3e105_skel.rN. f_equal. apply N2Z.inj. rewrite !N2Z.inj_mod,Z2N.id by lia.
 replace (Z.of_N g-4*x-12)%Z with (Z.of_N g+(-x-3)*4)%Z by lia. apply Z_mod_plus_full.
Qed.
End lin3e714_reserve.

Module lin3e134_inst.
Import lin3e83_law lin3e134_tok.
Local Open Scope Z_scope.
Theorem gap_m4a ka i j : 0 <= expZ i j -> (tokJ ka i j - 2) mod 4 = 1.
Proof.
  intros He. pose proof (lin3e105_model.tokJ_m12 ka i j ltac:(unfold expZ in He; lia)) as H.
  replace (tokJ ka i j - 2) with (1 + (3 * (tokJ ka i j / 12) + 2) * 4) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma shift_m4 X d : (X - 4 * d - 12) mod 4 = X mod 4.
Proof. replace (X - 4 * d - 12) with (X + (- d - 3) * 4) by ring. apply Z.mod_add. lia. Qed.
Theorem gap_m4b ka i j : 0 <= expZ i j -> ((14 - tokJ ka i j) / 3) mod 4 = 1.
Proof.
  intros He. pose proof (lin3e105_model.tokJ_m12 ka i j ltac:(unfold expZ in He; lia)) as H.
  replace (14 - tokJ ka i j) with ((1 + (- (tokJ ka i j / 12)) * 4) * 3) by lia. rewrite Z.div_mul by lia.
  rewrite Z.mod_add by lia. reflexivity.
Qed.
End lin3e134_inst.

Module lin3e714_read.
(* A register that keeps its margin keeps it over every word: one step appends `more` digits, so value, range and margin grow by the same factor. *)
Import lin3e82_word lin3e105_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3e93_sweep lin3e126_read lin3f79_train.
Local Open Scope nat_scope.
Local Opaque p4 BQ passesZ.
(* where a row leads: head digits, number of digits and residue of the next register *)
Definition headOf (e : row) (h : nat) := if turn e then flipH h else h.
Definition sizeOf (e : row) (h q : nat) := more e + q - (if turn e then (if Nat.eqb h 1 then 0 else 1) else 0).
Definition restOf (e : row) (g : N) := if turn e then match more e with 0 => 4 + rN g mod 2 | _ => rN g end else rN g.
(* the budget BQ of a size covers every row *)
Lemma row_cost k w b q e : b < 4 -> reads k w b (Z.of_nat q) = Some e ->
  (low e <= BQ q /\ fee e <= BQ q /\ 2 * fee e + 16 * Z.of_nat q + 300 <= p4 (more e) * BQ q)%Z.
Proof.
  intros B H.
  assert (C : (8 * passesZ (Z.of_nat q) + 80 * Z.of_nat q + 400 <= BQ q)%Z).
  { Local Transparent BQ. unfold BQ. Local Opaque BQ. cbv zeta. lia. }
  pose proof (passes_nn (Z.of_nat q) ltac:(lia)).
  destruct k, w; destruct b as [|[|[|[|b]]]]; (discriminate H || (exfalso; clear - B; lia) || clear B); apply Some_inj in H; subst e; cbn [low fee more];
    rewrite ?p4_0, ?p4_1, ?p4_2, ?p4_3; repeat split; lia.
Qed.
Lemma res4 V g : ((V + Z.of_N g) mod 4 = 0)%Z -> bres V = rN g.
Proof. unfold bres, rN. intro H. lia. Qed.
Lemma rN_lt g : rN g < 4.
Proof. unfold rN. pose proof (N.mod_lt g 4 ltac:(lia)). lia. Qed.
Lemma read_zl e k Hd q Iv g : 2 <= q -> hok Hd = true -> (zl (next e (k, Hd, q, Iv) g) * (if turn e then 2 else 1) = p4 (more e) * zl (k, Hd, q, Iv))%Z.
Proof.
  intros Q2 HH. pose proof (p4_pred (more e + q) ltac:(lia)) as S. rewrite p4plus in S.
  unfold next, zl. destruct Hd as [|hd [|? ?]]; [| |discriminate HH]; destruct (turn e); rewrite ?p4plus; lia.
Qed.
Lemma read_rest e k Hd q Iv g : 2 <= q -> hok Hd = true ->
  (if turn e then 2 <= more e /\ (plus e mod 8 = 0)%Z \/ more e = 0 /\ bres Iv = 1 /\ plus e = 3%Z else ((p4 (more e) * Z.of_nat (bres Iv) - plus e) mod 4 = 0)%Z) ->
  fits (next e (k, Hd, q, Iv) (Z.of_N g)) (kind e, headOf e (length Hd), sizeOf e (length Hd) q, restOf e g).
Proof.
  intros Q2 HH F. destruct (bres_spec Iv) as (d & Ed & _). pose proof (rN_lt g) as RL. unfold next, headOf, sizeOf, restOf.
  destruct (turn e).
  - assert (B : forall z, (z mod 4 = 0)%Z -> 2 <= q -> bokP (match more e with 0 => 4 + rN g mod 2 | _ => rN g end) (bres ((p4 (more e) * (z * p4 (q - 1) * 2 - Iv) + plus e) / 2 - Z.of_N g))).
    { intros z Hz _. pose proof (p4_pred (q - 1)) as PQ. destruct F as [[M P]|(M & B1 & P)].
      - destruct (more e) as [|[|n]]; [lia|lia|]. left. split; [exact RL|]. apply res4. rewrite !fourS. set (T := (p4 n * (z * p4 (q - 1) * 2 - Iv))%Z).
        replace (4 * (4 * p4 n) * (z * p4 (q - 1) * 2 - Iv))%Z with (16 * T)%Z by (unfold T; ring). lia.
      - rewrite M, P, p4_0. replace (1 * (z * p4 (q - 1) * 2 - Iv) + 3)%Z with (- Iv + 3 + z * p4 (q - 1) * 2)%Z by ring. apply par_aux; [exact B1|].
        assert (exists y, z = 4 * y)%Z as [y ->] by (exists (z / 4)%Z; lia). replace (4 * y * p4 (q - 1) * 2)%Z with (y * p4 (q - 1) * 2 * 4)%Z by ring. apply Z.mod_mul. lia. }
    destruct Hd as [|hd [|? ?]]; [| |discriminate HH]; cbn [length Nat.eqb flipH]; unfold zl; rewrite (p4_pred q) by lia; (split; [reflexivity|]; split; [reflexivity|]; split; [cbn [flipH Nat.eqb]; lia|]).
    + replace (2 * (4 * p4 (q - 1)))%Z with (4 * p4 (q - 1) * 2)%Z by ring. exact (B 4%Z eq_refl Q2).
    + replace (4 * (4 * p4 (q - 1)))%Z with (8 * p4 (q - 1) * 2)%Z by ring. exact (B 8%Z eq_refl Q2).
  - split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. left. split; [exact RL|]. apply res4.
    replace (p4 (more e) * Iv + plus e - Z.of_N g + Z.of_N g)%Z with (p4 (more e) * (Iv + Z.of_nat (bres Iv)) - (p4 (more e) * Z.of_nat (bres Iv) - plus e))%Z by ring.
    assert (exists y, p4 (more e) * Z.of_nat (bres Iv) - plus e = 4 * y)%Z as [y ->] by (exists ((p4 (more e) * Z.of_nat (bres Iv) - plus e) / 4)%Z; lia).
    replace (Iv + Z.of_nat (bres Iv))%Z with (4 * - d)%Z by lia. replace (p4 (more e) * (4 * - d) - 4 * y)%Z with ((p4 (more e) * - d - y) * 4)%Z by ring. apply Z.mod_mul. lia.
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
Theorem next_margin r X e k Hd q Iv m a g h' q' c : (1 <= r)%Z -> 2 <= q -> (400 <= m)%Z -> (-256 <= plus e <= 152)%Z -> (Z.abs (plus e) + 2 <= half e * a)%Z -> (0 <= g)%Z ->
  (half e * (kp (kind e) * X + g + a) + (half e - 1) <= p4 (more e) * kp k * X)%Z -> Mg (k, Hd, q, Iv) m ->
  (lin3xs6_rel.dn r * zl (k, Hd, q, Iv) <= lin3xs6_rel.nu r * (m - lin3xs6_rel.keep k X))%Z ->
  fits (next e (k, Hd, q, Iv) g) (kind e, h', q', c) -> margin r X (kind e) h' q' c (next e (k, Hd, q, Iv) g).
Proof.
  intros R Q2 M4 PL PA G U M D F. split; [exact F|]. exists (p4 (more e) * m / half e - g - a)%Z.
  split; [exact (next_Mg _ _ _ _ _ _ _ _ Q2 M4 PL PA G M)|]. pose proof (four_pos (more e)).
  pose proof (Mg_hok _ _ _ _ _ M) as HH.
  refine (lin3xs6_rel.lin (half e) (p4 (more e)) r _ _ _ _ R _ _ _ _ D);
    [unfold half; destruct (turn e); lia|lia|pose proof (read_zl e k Hd q Iv g Q2 HH); unfold half; lia|].
  assert (KP : forall k0, lin3xs6_rel.keep k0 X = (kp k0 * X)%Z) by (intro k0; unfold lin3xs6_rel.keep, kp; destruct (isV k0); reflexivity).
  rewrite !KP. unfold half in *. destruct (turn e); rewrite ?Z.div_1_r; lia.
Qed.
Theorem read_margin r X k h q b s w g : (1 <= r)%Z -> (256 <= X)%Z -> margin r X k h q b s -> (Z.of_N g + 300 <= 96 * X)%Z ->
  exists c, bokP b c /\ forall e, reads k w c (Z.of_nat q) = Some e -> (fee e <= Z.of_N g)%Z ->
  exists d, Read s w g d /\ margin r X (kind e) (headOf e h) (sizeOf e h q) (restOf e g) d /\ (lower s -> lower d).
Proof.
  intros R A F U. destruct (open_any _ _ _ _ _ _ _ R A F) as (Hd & Iv & m & -> & LH & J & M & Q2 & B & D).
  exists (bres Iv). split; [exact J|]. intros e H G. pose proof (bres_lt Iv) as Hb. pose proof (BQ_ge q) as BG.
  destruct (row_cost k w (bres Iv) q e Hb H) as (LB & _ & FB).
  destruct (row_fact _ _ _ _ _ Hb (Zle_0_nat q) H) as ((L0 & F0 & PL) & M3 & T).
  pose proof (Mg_hok _ _ _ _ _ M) as HH.
  pose proof (four_pos (more e)) as PP. pose proof (fourS q) as PS.
  assert (FM : (p4 (more e) * BQ q <= p4 (more e) * m)%Z) by (apply Z.mul_le_mono_nonneg_l; lia).
  exists (next e (k, Hd, q, Iv) (Z.of_N g)). subst h. split.
  - apply (read_ok k Hd q Iv w g e H). split; [exact G|]. unfold roomy. destruct (turn e).
    + split; [exact Q2|]. exists m. split; [|lia]. destruct Hd as [|hd [|? ?]]; cbn [Mg Span] in *; [lia|lia|contradiction].
    + unfold lval. rewrite PS. destruct Hd as [|hd [|? ?]]; cbn [Mg hv] in *; [| |contradiction]; (split; [lia|intros _ _; lia]).
  - match goal with |- ?A /\ _ => cut A end.
    { intro D'. split; [exact D'|]. intro L. destruct (lin3xs6_rel.boundsF _ _ _ _ _ _ _ R A D') as (a & Ma & _ & Ba & _). pose proof (BQ_ge (sizeOf e (length Hd) q)).
      exact (next_low e k Hd q Iv m a (Z.of_N g) ltac:(lia) ltac:(lia) ltac:(lia) M L Ma). }
    apply (next_margin r X e k Hd q Iv m 299); try assumption; try lia.
    + unfold half. destruct (turn e); lia.
    + unfold half. destruct (turn e); destruct T as (? & T); [destruct T as (_ & T & _)|destruct T as (T & _)]; pose proof (Z.mul_le_mono_nonneg_r _ _ X ltac:(lia) T); lia.
    + apply read_rest; [exact Q2|exact HH|]. destruct (turn e); apply T.
Qed.
End lin3e714_read.

Module lin3e714_step.
(* One step of a register with its margin, for every reserve r >= 1.
   read_to : the residue is known;  marker_any : a marker, for any residue it can pay. *)
Import lin3e82_word lin3e105_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3e93_sweep lin3e126_read lin3f79_train lin3e714_read.
Local Open Scope nat_scope.
Local Opaque BQ.
(* the step when the residue is known, as a function of the four numbers that describe a register *)
Definition after (K : skel) (w : word) (g : N) : option skel :=
  let '(k, h, q, b) := K in
  match reads k w b (Z.of_nat q) with Some e => Some (kind e, headOf e h, sizeOf e h q, restOf e g) | None => None end.
Theorem read_low r X k h q b s w g k' h' q' b' : (1 <= r)%Z -> (256 <= X)%Z -> b < 4 -> margin r X k h q b s ->
  (BQ q <= Z.of_N g <= 64 * X)%Z -> after (k, h, q, b) w g = Some (k', h', q', b') -> exists d, Read s w g d /\ margin r X k' h' q' b' d /\ (lower s -> lower d).
Proof.
  intros R A B F [L U] T. destruct (read_margin r X k h q b s w g R A F ltac:(lia)) as (c & J & K).
  assert (c = b) as -> by (unfold bokP in J; lia). unfold after in T. destruct (reads k w b (Z.of_nat q)) as [e|] eqn:E; [|discriminate T].
  injection T as <- <- <- <-. exact (K e eq_refl (Z.le_trans _ _ _ (proj1 (proj2 (row_cost k w b q e B E))) L)).
Qed.
Corollary read_to r X k h q b s w g k' h' q' b' : (1 <= r)%Z -> (256 <= X)%Z -> b < 4 -> margin r X k h q b s ->
  (BQ q <= Z.of_N g <= 64 * X)%Z -> after (k, h, q, b) w g = Some (k', h', q', b') -> exists d, Read s w g d /\ margin r X k' h' q' b' d.
Proof. intros R A B F U T. destruct (read_low _ _ _ _ _ _ _ _ _ _ _ _ _ R A B F U T) as (d & E & M & _). exact (ex_intro _ d (conj E M)). Qed.
Theorem marker_low r X k h q b s g : (1 <= r)%Z -> (256 <= X)%Z -> k <> KV -> margin r X k h q b s -> (mkGc k b q <= Z.of_N g)%Z -> (Z.of_N g <= 64 * X)%Z ->
  exists d, Read s Mark g d /\ margin r X k h (S q) (rN g) d /\ (lower s -> lower d).
Proof.
  intros R A K F L U. destruct (read_margin r X k h q b s Mark g R A F ltac:(lia)) as (c & J & C).
  assert (Hc : c < 4) by (unfold bokP in J; lia).
  destruct (reads k Mark c (Z.of_nat q)) as [e|] eqn:E; [|destruct k; [| |contradiction]; destruct c as [|[|[|[|c]]]]; try discriminate E; lia].
  destruct (row_cost k Mark c q e Hc E) as (_ & FB & _).
  specialize (C e eq_refl). assert (G : (fee e <= Z.of_N g)%Z).
  { unfold bokP, mkGc in *. destruct k; [| |contradiction]; destruct c as [|[|[|[|c]]]]; try (exfalso; lia); apply Some_inj in E; subst e; cbn [fee] in *;
      destruct b as [|[|[|[|[|b]]]]]; lia. }
  specialize (C G). destruct k; [| |contradiction]; destruct c as [|[|[|[|c]]]]; try (exfalso; lia); apply Some_inj in E; subst e; exact C.
Qed.
Corollary marker_any r X k h q b s g : (1 <= r)%Z -> (256 <= X)%Z -> k <> KV -> margin r X k h q b s -> (mkGc k b q <= Z.of_N g)%Z -> (Z.of_N g <= 64 * X)%Z ->
  exists d, Read s Mark g d /\ margin r X k h (S q) (rN g) d.
Proof. intros R A K F L U. destruct (marker_low _ _ _ _ _ _ _ _ R A K F L U) as (d & E & M & _). exact (ex_intro _ d (conj E M)). Qed.
Lemma end_K1 r X h q s g : (1 <= r)%Z -> (256 <= X)%Z -> (BQ q <= Z.of_N g <= 64 * X)%Z -> margin r X K1 h q 2 s ->
  exists d, Read s Short g d /\ margin r X KV h (q + 3) (rN g) d.
Proof. intros R A U F. rewrite (Nat.add_comm q). exact (read_to r X K1 h q 2 s Short g _ _ _ _ R A ltac:(lia) F U eq_refl). Qed.
(* a register on KV turns to KE *)
Theorem turn_any r X h q b s g : (1 <= r)%Z -> (256 <= X)%Z -> b = 2 \/ b = 3 -> margin r X KV h q b s -> (BQ q <= Z.of_N g <= 64 * X)%Z ->
  exists d, Read s Mark g d /\ margin r X KE h q (rN g) d.
Proof.
  intros R A B F [L U]. destruct (read_margin r X KV h q b s Mark g R A F ltac:(lia)) as (c & J & C).
  assert (c = b) by (unfold bokP in J; lia). subst c. assert (Z : q = 0 + q - 0) by lia. pose proof (BQ_ge q).
  destruct B; subst b; destruct (C _ eq_refl ltac:(cbn [fee]; lia)) as (d & E & M & _); exists d; (split; [exact E|]); rewrite Z; exact M.
Qed.
(* in the middle of its range the register reads any marker above the linear cost, and its value moves by the marker *)
Lemma mark_K1 q I g : (BQ q <= I <= 4 * p4 q - BQ q)%Z -> (BQ q <= Z.of_N g)%Z ->
  exists c, (4 <= c <= 28)%Z /\ (c mod 4 = 0)%Z /\ Read (K1, [0], q, I) Mark g (K1, [0], S q, (4 * I + c - Z.of_N g)%Z).
Proof.
  intros B G. pose proof (BQ_ge q). pose proof (bres_lt I) as Hb. pose proof (four_pos q).
  assert (T : exists e c, reads K1 Mark (bres I) (Z.of_nat q) = Some e /\ e = Row K1 false 1 c (low e) (fee e) /\ (4 <= c <= 28)%Z /\ (c mod 4 = 0)%Z).
  { destruct (bres I) as [|[|[|b]]]; do 2 eexists; (split; [reflexivity|]); (split; [reflexivity|]); split; [lia|reflexivity|lia|reflexivity|lia|reflexivity|lia|reflexivity]. }
  destruct T as (e & c & T & E & C & D). destruct (row_cost K1 Mark _ q e Hb T) as (L & F & _). exists c. split; [exact C|]. split; [exact D|].
  rewrite E in *. cbn [low fee] in *. apply (read_ok K1 [0] q I Mark g _ T). split; [cbn [fee]; lia|]. unfold roomy, lval. cbn [turn low hv]. rewrite fourS. lia.
Qed.
Theorem unwrap_r r X h q s g :
 (1<=r)%Z -> (256<=X)%Z -> margin r X KV h q 1 s -> (BQ q<=Z.of_N g)%Z -> (Z.of_N g<=64*X)%Z ->
 exists d,Read s Mark g d /\
 margin r X K1 (flipH h) (if Nat.eqb h 1 then q else q-1)%nat (4+rN g mod 2) d.
Proof.
 intros R A F L U. apply (read_to r X KV h q 1 s Mark g _ _ _ _ R A ltac:(lia) F (conj L U)).
 unfold after. cbn [reads kind turn more headOf restOf]. unfold sizeOf. cbn [turn more].
 destruct (Nat.eqb h 1);[rewrite Nat.sub_0_r|];reflexivity.
Qed.
(* a whole train: every gap pays the fee of the residue before it *)
Fixpoint pays (k : kd) (b q : nat) (gs : list N) : Prop :=
  match gs with [] => True | g :: t => (mkGc k b q <= Z.of_N g)%Z /\ pays k (rN g) (S q) t end.
Fixpoint endRes (b : nat) (gs : list N) : nat := match gs with [] => b | g :: t => endRes (rN g) t end.
Lemma endRes_app gs hs : forall b, endRes b (gs ++ hs) = endRes (endRes b gs) hs.
Proof. induction gs as [|a gs IH]; intro b; [reflexivity|]. exact (IH _). Qed.
Lemma endRes_snoc gs g b : endRes b (gs ++ [g]) = rN g.
Proof. exact (endRes_app gs [g] b). Qed.
Lemma pays_app k gs hs : forall b q, pays k b q gs -> pays k (endRes b gs) (q + length gs) hs -> pays k b q (gs ++ hs).
Proof.
  induction gs as [|g gs IH]; intros b q A B; cbn [app pays endRes length] in *; [rewrite Nat.add_0_r in B; exact B|].
  split; [exact (proj1 A)|]. apply IH; [exact (proj2 A)|]. rewrite Nat.add_succ_comm. exact B.
Qed.
Lemma pays_high k V gs : k <> KV -> Forall (fun g => (V <= Z.of_N g)%Z) gs -> forall b q, (forall j, j < length gs -> (BQ (q + j) <= V)%Z) -> pays k b q gs.
Proof.
  intros K F. induction F as [|g gs G F IH]; intros b q C; cbn [pays length] in *; [exact I|]. split.
  - pose proof (C 0 ltac:(lia)) as C0. rewrite Nat.add_0_r in C0. pose proof (BQ_ge q).
    unfold mkGc. destruct k, b as [|[|[|[|[|b]]]]]; try contradiction; lia.
  - apply IH. intros j J. rewrite Nat.add_succ_comm. apply C. lia.
Qed.
Theorem train_low r X k h gs : (1 <= r)%Z -> (256 <= X)%Z -> k <> KV -> Forall (fun g => (Z.of_N g <= 64 * X)%Z) gs ->
  forall q b s, pays k b q gs -> margin r X k h q b s -> exists d, Train s gs d /\ margin r X k h (q + length gs) (endRes b gs) d /\ (lower s -> lower d).
Proof.
  intros R A K U. induction U as [|g gs G U IH]; intros q b s P M; cbn [length endRes].
  - exists s. rewrite Nat.add_0_r. exact (conj (train_nil s) (conj M (fun L => L))).
  - destruct P as [P0 P]. destruct (marker_low r X k h q b s g R A K M P0 G) as (a & E & Ma & La).
    destruct (IH (S q) (rN g) a P Ma) as (d & T & Md & Ld). exists d. split; [exact (train_cons _ _ _ _ _ E T)|].
    rewrite <- Nat.add_succ_comm. exact (conj Md (fun L => Ld (La L))).
Qed.
Corollary train_margin r X k h gs : (1 <= r)%Z -> (256 <= X)%Z -> k <> KV -> Forall (fun g => (Z.of_N g <= 64 * X)%Z) gs ->
  forall q b s, pays k b q gs -> margin r X k h q b s -> exists d, Train s gs d /\ margin r X k h (q + length gs) (endRes b gs) d.
Proof. intros R A K U q b s P M. destruct (train_low _ _ _ _ _ R A K U _ _ _ P M) as (d & T & D & _). exact (ex_intro _ d (conj T D)). Qed.
(* One floor V under every gap pays for all markers, if it covers the cost of the last size. *)
Corollary floor_train r X k h V gs : (1<=r)%Z -> (256<=X)%Z -> k<>KV -> Forall (fun g=>(V<=Z.of_N g<=64*X)%Z) gs ->
 forall q b s,(BQ (q+(length gs-1))<=V)%Z -> margin r X k h q b s -> exists d,Train s gs d /\ margin r X k h (q+length gs) (endRes b gs) d.
Proof.
 intros R A K F q b s C. apply (train_margin r X k h gs R A K (Forall_impl _ (fun g H=>proj2 H) F)).
 apply (pays_high k V gs K (Forall_impl _ (fun g H=>proj1 H) F)). intros j J. exact (BQ_up (q+j) _ _ C ltac:(lia)).
Qed.
End lin3e714_step.

Module lin3e734_hold.
Import lin3e51_wakef lin3e105_skel lin3e111_marg lin3e123_tg lin3e714_reserve lin3e93_sweep
  lin3e17_val lin3e107_cfold lin3e131_frzt1 lin3e131_tgw lin3f79_base lin3e126_read lin3f79_train lin3e714_read.
Local Open Scope nat_scope.
Local Opaque BQ.
Theorem contact_margin r X t h q b s N c :
 (1<=r)%Z -> (256<=X)%Z -> margin r X (sourceK t) h q b s ->
 (BQ q<=Z.of_nat N)%Z ->
 (Z.of_nat N+(if isV (sourceK t) then 0 else 40)<=(if isV (sourceK t) then 64 else 32)*X)%Z ->
 contactResidue t b c (Z.of_nat N) ->
 exists a, prepared t b N s a /\ margin r X (kind (contact t)) (nextH t h) (nextQ t h q) c a /\ (lower s -> lower a).
Proof.
 intros R A F L U C.
 destruct (open_any _ _ _ _ _ _ _ R A F) as (Hd & I & m & -> & <- & J & M & Q & B & D). pose proof (BQ_ge q).
 exists (next (contact t) (sourceK t,Hd,q,I) (Z.of_nat N)). split.
 - exists Hd,q,I,m. repeat (split;[first [reflexivity|lia|exact J|exact M|exact (proj1 (C I J))]|]). exact L.
 - assert (Ma:margin r X (kind (contact t)) (nextH t (length Hd)) (nextQ t (length Hd) q) c (next (contact t) (sourceK t,Hd,q,I) (Z.of_nat N))).
 { refine (next_margin r X (contact t) _ Hd q I m 39 _ _ _ c R _ _ _ _ _ _ M D (contact_fits t Hd q I b c _ ltac:(lia) C J (Mg_hok _ _ _ _ _ M)));
     destruct t; unfold half; cbn [contact turn more plus kind kp sourceK isV] in *; rewrite ?p4_0, ?p4_1; lia. }
   split;[exact Ma|]. destruct (open_any _ _ _ _ _ _ _ R A Ma) as (Hd' & I' & m' & E & _ & _ & Ma' & _ & B' & _). rewrite <-E in Ma'. pose proof (BQ_ge (nextQ t (length Hd) q)).
   intro Lo. refine (next_low (contact t) _ Hd q I m m' _ _ _ _ M Lo Ma');[lia|destruct t;cbn;lia|lia].
Qed.
Theorem frozen_any r X t h q b p s g n :
 let u:=train_size t p in let z:=Z.of_N (6*lin3b1_jump.LpN u) in
 (1<=r)%Z -> (256<=X)%Z -> margin r X (sourceK t) h q b s ->
 (BQ q<=z)%Z ->
 (z+(if isV (sourceK t) then 0 else 40)<=(if isV (sourceK t) then 64 else 32)*X)%Z ->
 charge p u n g -> (forall d,bokP b d -> accepts t d) ->
 exists a, frozen_contact s p u g n a /\ margin r X (kind (contact t)) (nextH t h) (nextQ t h q) (nextB t) a.
Proof.
 intros u z R A F L U G C.
 pose proof (contact_residue t b u C) as V. unfold z in *. rewrite room_Z in L,U,V.
 destruct (contact_margin r X t h q b s _ _ R A F L U V) as (a & E & M & _).
 exists a. exact (conj (frozen_first _ _ _ _ _ _ _ G E) M).
Qed.
Definition reads_word s p g a :=
 StepOKL s (fun r=>fzB p ([S0]^^(N.to_nat g) *> r)) (fzcl p+N.to_nat g+6) a.
Definition Bword p g (r:side) := fzB (2*p+3) ([S0]^^(N.to_nat g) *> r).
Definition BRead s p g a := StepOKL s (Bword p g) (fzcl (2*p+3)+N.to_nat g+6) a.
Lemma finish_contact s p u g n a d y :
 frozen_contact s p u g n a ->
 Train a (dtsN u) d -> Read d Short (g-n) y -> reads_word s p g y.
Proof.
 intros F V E. exact (first_join _ _ _ _ _ _ _ F (behind_ok _ _ _ _ _ V E)).
Qed.
End lin3e734_hold.

Module lin3e478_ratio.
Definition price c a := 7395*c*1021^Z.of_nat a.
Definition limit x a := 2^(x+8*Z.of_nat a).
Definition bracket c x a :=
 0<=x /\ price c a<limit x a /\ 256*limit x a<=1021*price c a.
Lemma lift_price c a i : price c (a+i)=1021^Z.of_nat i*price c a.
Proof.
 unfold price. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. ring.
Qed.
Lemma lift_limit x a i : 0<=x ->
 limit x (a+i)=256^Z.of_nat i*limit x a.
Proof.
 intro H. unfold limit. rewrite Nat2Z.inj_add.
 replace (x+8*(Z.of_nat a+Z.of_nat i)) with (x+8*Z.of_nat a+8*Z.of_nat i) by ring.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. rewrite Z.mul_comm. reflexivity.
Qed.
Lemma tick_limit x a : 0<=x -> limit (x+8) a=256*limit x a.
Proof.
 intro H. unfold limit.
 replace (x+8+8*Z.of_nat a) with (8+(x+8*Z.of_nat a)) by ring.
 rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Definition stride c x a :=
 if 1021^5*price c a <? 256^6*limit x a then 5%nat else 4%nat.
Theorem next_bracket c x a :
 bracket c x a -> bracket c (x+8) (a+stride c x a).
Proof.
 intros (X & A & B).
 unfold bracket. rewrite tick_limit,lift_limit,lift_price by lia.
 unfold stride. destruct (1021^5*price c a <? 256^6*limit x a) eqn:E.
 - change (1021^Z.of_nat 5) with (1021^5). change (256^Z.of_nat 5) with (256^5). lia.
 - change (1021^Z.of_nat 4) with (1021^4). change (256^Z.of_nat 4) with (256^4). lia.
Qed.
Lemma below_price c x a j : 0<=x -> (a<=j)%nat ->
 price c j<limit x j -> price c a<limit x a.
Proof.
 intros X H. induction H as [|j _ IH];intro B;[exact B|]. apply IH. rewrite <-Nat.add_1_r in B.
 rewrite lift_limit,lift_price in B by lia.
 assert (L:0<limit x j) by (unfold limit;apply Z.pow_pos_nonneg;lia). lia.
Qed.
End lin3e478_ratio.
