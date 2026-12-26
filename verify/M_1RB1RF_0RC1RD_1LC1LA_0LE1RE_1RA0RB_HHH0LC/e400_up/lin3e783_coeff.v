From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e508_dist lin3e579_speed lin3e584_row lin3e591_transfer lin3e591_orbit lin3e592_base lin3e592_gain lin3e591_adjust lin3e644_coeff lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lamT.
Definition earlyGain l := l*muL l*(1+4*l)*(1+l*muL l).
Definition earlyCoef z := earlyGain (lamT (S (rowIndex z)))*adjustment z.
Lemma gain_split l : gainDown l=lamNext l*earlyGain l.
Proof. rewrite gain_factored. unfold earlyGain,lamNext. ring. Qed.
Lemma early_bound l : 2<=l -> 1<=earlyGain l<=gainDown l.
Proof.
 intro L. rewrite gain_split.
 assert (M:1<=muL l) by (unfold muL;lia).
 assert (A:1<=earlyGain l).
 { unfold earlyGain. assert (1<=l*muL l) by nia. assert (1<=l*muL l*(1+4*l)) by nia. nia. }
 pose proof (lamNext_ge l L). nia.
Qed.
Theorem early_coefficient z : coeff (S z) (earlyCoef z).
Proof.
 set (i:=S (rowIndex z)).
 unfold earlyCoef. fold i.
 split;[exact (product_range _ _ _ _ (early_bound _ (lamT_ge i))
    (conj (proj1 (square_adjustment z)) (Z.le_refl _)))|].
 split;[apply Z.divide_mul_r,adjustment_fifteen|].
 destruct (scale_fours i) as [q Q]. rewrite <-p4_eq in Q.
 destruct (start_div z) as [b B]. fold i in B.
 change (p4 (speed (S i)) | earlyGain (lamT i)*adjustment z).
 replace (speed (S i)) with (speed i+speed i)%nat by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
 rewrite quad_plus,B. unfold earlyGain.
 exists (q*muL (lamT i)*(1+4*lamT i)*(1+lamT i*muL (lamT i))*b).
 rewrite Q. ring.
Qed.
