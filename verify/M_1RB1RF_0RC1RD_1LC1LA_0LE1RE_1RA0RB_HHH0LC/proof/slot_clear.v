(* The prices of a slot keep clear of the borders of the rungs by their low digits. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require price_charge_at register_jump register_state row_order row_tenth size_costs size_level strip_head strip_search token_tests row_toll.
From L3 Require Import child_enter cut_date row_table register_size.

Module slot_clear_numbers.
Local Open Scope Z_scope.
(* Why a price keeps away from every border at which a register turns in another way. Integers only.
   digits P f W y : 15 y is -W modulo 4^(f+5), and W is a small multiple of 3, 60 P <= W <= 5 P^2;
   floorOK P f : the floor f is below P/3, and 4^f is at least 1664 P^2, so W and every size are small against it;
   adicAt P f y : the price y has such digits above a floor f.
   apart : a multiple of D = 4^e that is neither 0 nor 2*4^n misses 2*4^n by D/2.
   borders : R = 15 y + W - 128 X is a multiple of 4^(f+5) and 1 modulo 3, so 4^t R keeps away from every 2*4^n. Each border is one choice of t and n:
   the toll (toll_gap, 0 and P+2), the last edge (below_empty, 0 and 0) and the rungs (strip_slot.deep_numbers, t and P-t). *)
Local Notation chargeAt := price_charge_at.chargeAt.
Definition digits (P f:nat) (W y:Z) : Prop := (p4 (f+5) | 15*y+W) /\ (3 | W) /\ 60*Z.of_nat P<=W<=5*(Z.of_nat P*Z.of_nat P).
Definition floorOK (P f:nat) : Prop := (N.to_nat 512<=P /\ 6<=f /\ 3*f+4<=P)%nat /\ 1664*(Z.of_nat P*Z.of_nat P)<=p4 f.
Definition adicAt (P f:nat) (y:Z) : Prop := floorOK P f /\ exists W,digits P f W y.
Lemma four_mod3 n : p4 n mod 3=1.
Proof. destruct n as [|n];[reflexivity|]. pose proof (register_size.LpN_Z n). lia. Qed.
(* Either D divides 2*4^n, or 2*4^n is at most D/2. *)
Lemma apart e n R : (p4 e | R) -> R<>0 -> R<>2*p4 n -> p4 e<=2*Z.abs (R-2*p4 n).
Proof.
 intros Dr N0 N1. assert (Far:forall x,(p4 e | x) -> x<>0 -> p4 e<=Z.abs x) by (intros x Dx Nx;apply Z.divide_pos_le;[lia|apply Z.divide_abs_r;exact Dx]).
 pose proof (register_size.four_pos n). destruct (le_lt_dec e n) as [L|L].
 - pose proof (Far _ (Z.divide_sub_r _ _ _ Dr (Z.divide_mul_r _ 2 _ (register_size.p4_div e n L))) ltac:(lia)). lia.
 - pose proof (Far _ Dr N0). pose proof (register_size.compare_p4 (S n) e L) as M. rewrite register_size.fourS in M. lia.
Qed.
Section Num.
Variables (P f:nat) (y:Z).
Hypothesis Ad : adicAt P f y.
Local Notation X := (p4 P).
Theorem borders : exists W,60*Z.of_nat P<=W<=5*(Z.of_nat P*Z.of_nat P) /\ let R:=15*y+W-128*X in
 forall t n,512*p4 (f+t)<=Z.abs (p4 t*R-2*p4 n).
Proof.
 destruct Ad as (((_ & F6 & F3) & _) & W & Dv & (w & Dw) & Wb). exists W. split;[exact Wb|]. intros R t n.
 assert (Dr:(p4 (f+5) | R)) by (apply Z.divide_sub_r;[exact Dv|apply Z.divide_mul_r,(register_size.p4_div (f+5) P);lia]).
 assert (M:(p4 t*R) mod 3=1).
 { rewrite Z.mul_mod,four_mod3 by lia. pose proof (four_mod3 P) as Xm. replace (R mod 3) with 1 by (unfold R;lia). reflexivity. }
 pose proof (four_mod3 n) as Nm. pose proof (apart (t+(f+5)) n (p4 t*R) ltac:(rewrite register_size.p4plus;apply Z.mul_divide_mono_l;exact Dr) ltac:(lia) ltac:(lia)) as A.
 rewrite !register_size.p4plus in *. change (p4 5) with 1024 in A. lia.
Qed.
(* The price keeps a distance of eight LpN from the toll, on either side. *)
Theorem toll_gap t : 3*t=32*X-9*Z.of_nat P-20 -> y+8*Z.of_N (register_jump.LpN f)<=t \/ t+8*Z.of_N (register_jump.LpN f)<=y.
Proof.
 destruct borders as (W & Wb & Far). intro T. specialize (Far 0%nat (S (S P))). rewrite Nat.add_0_r,!register_size.fourS in Far.
 pose proof (proj2 (proj1 Ad)). pose proof (register_size.L_A f) as Lf. change (p4 0) with 1 in Far. lia.
Qed.
(* The seed of such a price has the digits that a fall asks for: modulo 4*4^f, 15 times the seed is 4 W up to a small number. *)
Theorem seed_digits : size_costs.RegSz P -> y mod 2=1 -> strip_search.digits P (f-1) (strip_search.lowStart P y).
Proof.
 intros R O. pose proof (register_head.AP_four P ltac:(pose proof (proj1 R);lia)) as A4. rewrite (row_tenth.ap_form P R) in A4. pose proof (proj1 R) as Big.
 destruct Ad as (((_ & F6 & F3) & Sq) & W & Dv & _ & W1 & W2). clear Ad R.
 assert (P2:976*Z.of_nat P<=Z.of_nat P*Z.of_nat P) by (clear - Big;nia).
 destruct Dv as (a & Q). destruct (register_size.p4_div f P ltac:(lia)) as (b & Xf). rewrite register_size.p4plus in Q. change (p4 5) with 1024 in Q.
 assert (D1:p4 f=4*p4 (f-1)) by (clear - F6;replace f with (S (f-1)) at 1 by lia;apply register_size.fourS).
 split;[clear - F6 F3;lia|]. apply (strip_search.digits_of _ _ _ 15 (4*W-180*Z.of_nat P-240));unfold strip_head.marginSize;rewrite ?register_size.fourS,<-?D1.
 - reflexivity.
 - exists (90*b-1024*a). clear - Q Xf. unfold strip_search.lowStart,price_charge_at.chargeAt. lia.
 - clear - W1 Big. lia.
 - clear - W2 Sq P2 Big. lia.
 - pose proof (register_size.fourS (P-1)) as Xp. replace (S (P-1)) with P in Xp by lia. clear - A4 O Xp. unfold strip_search.lowStart,price_charge_at.chargeAt in *. lia.
 - clear - Sq P2 Big D1. lia.
Qed.
(* Past size P and below the toll the price lands at a smaller size. *)
Theorem adic_drop : size_costs.RegSz P -> y mod 2=1 -> price_register.AP P<y<price_register.tollL P -> row_order.dropAt P y (row_toll.fall P y).
Proof.
 intros R O [Lo Hi]. pose proof (seed_digits R O) as C. refine (proj2 (row_toll.aligned_drop P (f-1) (f-1) y R O ltac:(pose proof (proj1 C);lia) (proj2 C) _ Lo)).
 pose proof (word_top.LpN_mono (f-1) f (Nat.le_sub_l f 1)) as Lm. pose proof (price_register.LpN_ge5 f ltac:(destruct Ad as (((_ & F6 & _) & _) & _);lia)) as L5.
 destruct (toll_gap _ (row_tenth.toll_form P R)) as [G|G];unfold landing_residue.startBand;lia.
Qed.
Theorem below_empty : ~(512*X-40*p4 f<15*chargeAt P y<=512*X).
Proof.
 destruct borders as (W & Wb & Far). specialize (Far 0%nat 0%nat). rewrite Nat.add_0_r in Far. change (p4 0) with 1 in Far. pose proof (proj2 (proj1 Ad)).
 pose proof (proj1 (proj1 (proj1 Ad))). unfold price_charge_at.chargeAt. lia.
Qed.
End Num.
End slot_clear_numbers.

Module slot_clear.
Import row_table.
Local Open Scope Z_scope.
(* One floor for the sizes of a level: the size of the contact row (j=0) and those of the rows i behind it (j=i+1). *)
Definition floorR (k j:nat) : nat := (8*(k+j)+64)%nat.
Lemma floors k j : (j+3<=k)%nat -> slot_clear_numbers.floorOK (size_costs.PL k j) (floorR k j).
Proof.
 intro J. set (P:=size_costs.PL k j). pose proof (cut_price.size_at k j ltac:(lia)) as E. pose proof (cut_price.size_top k j ltac:(lia)) as T. fold P in E,T.
 destruct (word_value.line_below 21 1 3 k ltac:(apply Z.leb_le;reflexivity) ltac:(apply Z.leb_le;reflexivity) ltac:(lia)) as [_ G].
 assert (B:1<=p4 j) by (pose proof (four_pos j);lia). pose proof (Z.mul_le_mono_nonneg_r _ _ (46*p4 k-8) ltac:(lia) B).
 set (e:=2*(Z.of_nat k+Z.of_nat j)+4) in T. split;[unfold floorR;lia|].
 pose proof (Z.mul_le_mono_nonneg (Z.of_nat P) (2^e) (Z.of_nat P) (2^e) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) : Z.of_nat P*Z.of_nat P<=2^e*2^e) as Sq. rewrite <-Z.pow_add_r in Sq by (unfold e;lia).
 apply Z.le_trans with (2^11*2^(e+e));[lia|]. rewrite p4_eq. unfold floorR. rewrite <-Z.pow_add_r,token_tests.pow4_2 by (unfold e;lia). apply Z.pow_le_mono_r;unfold e;lia.
Qed.
Section Row.
Variables (k i:nat).
Hypothesis I : (i+4<=k)%nat.
Local Notation P := (size_costs.PL k (S i)).
Variables (r:Z) (u h:nat).
Local Notation d := (mkLd k i).
(* The same exponent works for the price at the last marker and for
   both earlier prices that determine the fee. *)
Theorem value_digits : (k+i+10<=2^i*(u-h))%nat ->
 slot_clear_numbers.digits P (floorR k (S i)) (-15*row_table.cT k i) (row_order.valueAt d r u h).
Proof.
  intros Far. pose proof (cut_date.price_digits k i r u h I Far) as Dv.
  pose proof (cut_price.price_cone k i ltac:(lia)) as [(L & U) _]. split; [|split; [exists (-5*row_table.cT k i); ring|lia]].
  replace (15*row_order.valueAt d r u h + -15*row_table.cT k i)
      with (15*(row_order.valueAt d r u h - row_table.cT k i)) by ring.
  apply Z.divide_mul_r. apply (Z.divide_trans _ _ _ (register_size.p4_div (floorR k (S i)+5) (8*(k+i+10)) ltac:(unfold floorR;lia)) Dv).
Qed.
End Row.
(* From the date v on the last price of a row has settled last digits, above the floor f. *)
Definition settled d r (f v:nat) := forall w,(v<=w)%nat -> slot_clear_numbers.adicAt (dP d) f (row_order.valueAt d r w (row_order.wideMarker d r w)).
(* This holds from the date of a row on: at least half of the turns came after its last marker. *)
Theorem clear_after k i r u v : let d:=mkLd k i in
 (i+4<=k)%nat -> cut_date.dateOK k i u -> (u<=v)%nat -> settled d r (floorR k (S i)) v.
Proof.
 intros d I D V w U. pose proof (proj1 (row_order.usable d r w)) as B.
 pose proof (Nat.div_mod_eq w 2). pose proof (Nat.mod_upper_bound w 2 ltac:(lia)).
 pose proof (cut_date.elapsed k i u (w/2) I D ltac:(lia)) as G.
 pose proof (Nat.mul_le_mono_l (w/2) (w-row_order.wideMarker d r w) (2^i) ltac:(lia)) as Far.
 split;[exact (floors k (S i) ltac:(lia))|]. eexists. apply (value_digits k i I r w _);lia.
Qed.
End slot_clear.

Module slot_rest.
Import register_jump.
Local Open Scope Z_scope.
(* What a fee leaves pays the short word or stands on a rung, by its last digits.
   Pure integers, no machine. *)
Lemma quarter r : 8<=r -> forall n,r<8*p4 (S n) -> exists w,(w<=n)%nat /\ 2*p4 (S w)<=r<8*p4 (S w).
Proof.
 intros Lo n. induction n as [|n IH];intro Up;[exists 0%nat;split;[lia|exact (conj Lo Up)]|].
 destruct (Z_lt_ge_dec r (8*p4 (S n))) as [L|G];[destruct (IH L) as (w & W & I);exists w;split;[lia|exact I]|].
 exists (S n). rewrite (register_size.fourS (S n)) in *. lia.
Qed.
(* The rest g > 0 of a fee is -Kc/3 up to a multiple of D = 4^h, and the word needs B0. Three times what is missing is r, up to a small number, and D divides r.
   If r is negative, the rest pays. It is not 0. Otherwise it lies between 2 and 8 times some 4^(w+1), and three times the room e at the size w is 8 times 4^(w+1) less r.
   As D divides 4^(w+2), the room lies just below a multiple of D/4: it is large. *)
Theorem rest_stands P n h Kc g B0 : let Nc:=Kc-18*Z.of_nat P-20 in
 (n<=2*P+2)%nat -> (exists m,13<=m /\ Nc=3*m+1) -> (p4 h | 3*g+Kc) -> 0<g -> B0=8*Z.of_N (LpN n)-6*Z.of_nat P-4 -> 4*Kc+500*Z.of_nat P+5000<p4 h ->
 6<=g-B0 \/ exists w,(w<=n)%nat /\ let e:=g+8*Z.of_N (LpN w)-B0 in Z.of_nat (36*w+44)<=2*e /\ e+11<=6*Z.of_N (LpN w).
Proof.
 intros Nc Hn (m & M & Em) (a & R) G EB Big.
 pose proof (register_size.LpN_Z n) as Ln. set (D:=p4 h) in *. pose proof (register_size.four_pos (S n)) as Q0.
 assert (E0:3*(g-B0)=a*D-8*p4 (S n)-Nc) by (unfold Nc;lia). assert (A0:1<=a) by (clear - R G Big Em M;unfold Nc in *;nia).
 assert (Dv:forall x,(h<=S (S x))%nat -> (D | 8*p4 (S x))).
 { intros x X. replace (8*p4 (S x)) with (2*p4 (S (S x))) by (rewrite (register_size.fourS (S x));ring). apply Z.divide_mul_r. exact (register_size.p4_div h (S (S x)) X). }
 (* a multiple of D that is 0 modulo three keeps D/2 from 8*4^(n+1) *)
 assert (Ap:D<=2*Z.abs (a*D-8*p4 (S n))).
 { pose proof (slot_clear_numbers.apart h (S (S n)) (a*D) (Z.divide_factor_r D a)) as Ap. rewrite register_size.fourS in Ap. fold D in Ap.
   pose proof (slot_clear_numbers.four_mod3 (S n)) as L. replace (2*(4*p4 (S n))) with (8*p4 (S n)) in Ap by ring. apply Ap;unfold Nc in *;clear - R G L M Em;lia. }
 destruct (Z_le_gt_dec (8*p4 (S n)) (a*D)) as [N|N];[left;lia|right].
 destruct (quarter (8*p4 (S n)-a*D) ltac:(lia) n ltac:(nia)) as (w & Wn & I). exists w. split;[exact Wn|].
 pose proof (register_size.LpN_Z w) as Lw.
 assert (K:(h<=S (S w))%nat).
 { apply Nat.nlt_ge. intro X. pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S (S (S w)))) (Z.of_nat h) ltac:(lia) ltac:(lia)) as Y.
   rewrite <-!(p4_eq (S (S (S w)))),<-!(p4_eq h) in Y. rewrite !(register_size.fourS (S _)) in Y. fold D in Y. lia. }
 assert (Y1:D<=8*p4 (S w)-8*p4 (S n)+a*D) by (apply Z.divide_pos_le;[lia|exact (Z.divide_add_r _ _ _ (Z.divide_sub_r _ _ _ (Dv w K) (Dv n ltac:(lia))) (Z.divide_factor_r D a))]).
 split;lia.
Qed.
End slot_rest.
