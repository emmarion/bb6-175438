(* lin3xz3_num, by hand (stage lin3xz3): THE EVEN BAND AP .. 8.67 X HAS NO THIN SET.  Integers only.
   adicAt P f y : the price y of a row of size P is -w modulo 2^V, 3 | 3 w, 19 P <= 3 w <= P^2, and 2^V is large against the floor 4^f (lin3xx3_fit.floorOK), 4^f against P^2.
   sliver_empty : no price between AP and 8 X + 11 P + 95;   below_empty : none with 512 X - 40 4^f < 15 A <= 512 X;
   above_empty  : where the whole train does not fall (lin3xx3_deep.deep_window) there is no price either.   No row, no level. *)
From Coq Require Import Arith ZArith Lia Znumtheory.
From L3 Require lin3xx3_fit lin3xx3_num lin3xx0_root lin3ex5_tie lin3e774_residue lin3e772_index lin3xx1_num lin3xu9_mark.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation scale := lin3e774_residue.scale.
Local Notation chargeAt := lin3e772_index.chargeAt.
Definition adicAt (P f:nat) (y:Z) : Prop := lin3xx3_fit.floorOK P f /\ exists V w,0<=V<=2*Z.of_nat P /\ (2^V | 3*y+3*w) /\ 19*Z.of_nat P<=3*w<=Z.of_nat P*Z.of_nat P /\ 1000*scale f<=2^V /\ Z.of_nat P*Z.of_nat P<=scale f.
Lemma small_zero D n : (D | n) -> -D<n<D -> n=0.
Proof. intros (c & E) B. destruct (Z.lt_trichotomy c 0) as [C|[C|C]];[exfalso;nia|subst c;lia|exfalso;nia]. Qed.
Lemma four_mod5 n : exists q,4^Z.of_nat n=5*q+1 \/ 4^Z.of_nat n=5*q+4.
Proof.
 induction n as [|n (q & [E|E])];[exists 0;left;reflexivity| |];rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;rewrite E.
 - exists (4*q). right. ring. - exists (4*q+3). left. ring.
Qed.
Lemma pow_div V n : 0<=V<=2*Z.of_nat n -> (2^V | 4^Z.of_nat n).
Proof. intro H. rewrite lin3xx0_root.pow4_two by lia. apply lin3ex5_tie.pow2_div. lia. Qed.
Section Num.
Variables (P f:nat) (y:Z).
Hypothesis Ad : adicAt P f y.
Local Notation X := (4^Z.of_nat P).
Theorem sliver_empty : ~(8*X-3*Z.of_nat P-12<y<8*X+11*Z.of_nat P+95).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intro B. pose proof (lin3e774_residue.scale_pos f) as F0.
 assert (P5:512<=Z.of_nat P) by lia.
 assert (D2:(2^V | 3*y+3*w-24*X)) by (apply Z.divide_sub_r;[exact Dv|apply Z.divide_mul_r,pow_div;exact Vb]).
 assert (Pp:512*Z.of_nat P<=Z.of_nat P*Z.of_nat P) by (apply Z.mul_le_mono_nonneg_r;lia).
 pose proof (small_zero _ _ D2 ltac:(lia)). lia.
Qed.
Local Notation E := (15*chargeAt P y-512*X).
Local Notation D0 w := (60*w-180*Z.of_nat P-240).
Lemma shift w : E+D0 w=20*(3*y+3*w)-512*X.
Proof. unfold lin3e772_index.chargeAt. ring. Qed.
Lemma not_zero w : 20*(3*y+3*w)-512*X<>0.
Proof. destruct (four_mod5 P) as (q & [Q|Q]);rewrite Q;lia. Qed.
Lemma far V w : 0<=V<=2*Z.of_nat P -> (2^V | 3*y+3*w) -> (2^V | E+D0 w).
Proof. intros Vb Dv. rewrite shift. apply Z.divide_sub_r;apply Z.divide_mul_r;[exact Dv|exact (pow_div _ _ Vb)]. Qed.
Theorem below_empty : ~(512*X-40*scale f<15*chargeAt P y<=512*X).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intro B. pose proof (lin3e774_residue.scale_pos f) as F0.
 pose proof (far V w Vb Dv) as Fr. pose proof (not_zero w) as Nz. rewrite <-shift in Nz. pose proof (small_zero _ _ Fr ltac:(lia)). lia.
Qed.
Theorem above_empty t : (t<P)%nat -> 0<E -> ~(8*scale (P-t)-160*scale (f+t)<scale t*E<8*scale (P-t)+15*scale f+50).
Proof.
 destruct Ad as ((F1 & _) & V & w & Vb & Dv & (W1 & W2) & Sm & Sq). intros T E0 B. pose proof (lin3e774_residue.scale_pos f) as F0. assert (P5:512<=Z.of_nat P) by lia.
 pose proof (far V w Vb Dv) as Fr. pose proof (not_zero w) as Nz. rewrite <-shift in Nz. 
 assert (Dp:0<D0 w) by lia. assert (Dl:D0 w<=20*scale f) by lia.
 destruct (lin3xx3_num.window_split P f t E T B) as [(T2 & Lo & Hi)|(_ & Sl)].
 2:{ pose proof (small_zero _ _ Fr ltac:(lia)). lia. }
 set (Y:=8*scale (P-2*t)) in *.
 assert (Ys:Y=2^(2*Z.of_nat (P-2*t)+3)) by (unfold Y,lin3e774_residue.scale;rewrite lin3xx0_root.pow4_two by lia;rewrite Z.pow_add_r by lia;change (2^3) with 8;ring).
 destruct (Z_le_gt_dec V (2*Z.of_nat (P-2*t)+3)) as [L|L].
 - assert (Dy:(2^V | E+D0 w-Y)) by (apply Z.divide_sub_r;[exact Fr|rewrite Ys;apply lin3ex5_tie.pow2_div;lia]).
   pose proof (small_zero _ _ Dy ltac:(lia)) as Zz. rewrite shift in Zz.
   destruct (lin3xx1_num.four_mod3 (Z.of_nat P) ltac:(lia)) as (a & Ea). destruct (lin3xx1_num.four_mod3 (Z.of_nat (P-2*t)) ltac:(lia)) as (b & Eb).
   unfold Y,lin3e774_residue.scale in Zz. lia.
 - destruct Fr as (c & Ec). assert (C1:1<=c) by (destruct (Z_le_gt_dec c 0) as [C|C];[exfalso;assert (c*2^V<=0) by (apply Z.mul_nonpos_nonneg;lia);lia|lia]).
   assert (1*2^V<=c*2^V) by (apply Z.mul_le_mono_nonneg_r;lia).
   assert (Two:2*Y<=2^V) by (rewrite Ys;replace (2*2^(2*Z.of_nat (P-2*t)+3)) with (2^(1+(2*Z.of_nat (P-2*t)+3))) by (rewrite Z.pow_add_r by lia;reflexivity);apply Z.pow_le_mono_r;lia).
   lia.
Qed.
End Num.
