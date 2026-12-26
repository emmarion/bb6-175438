From L3 Require lin3e27_geo lin3e34_tr lin3e8_arith lin3h15_base lin3h22_values.
From L3 Require Import lin3e8_arith.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3h15_base.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e27_geo lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due lin3e257_exit.exitR.
Lemma newL_none P r : newL P r []=[r].
Proof. reflexivity. Qed.
Lemma newL_one P r a : newL P r [a]=[r;4*r-3*a].
Proof. unfold newL. cbn [map trR]. unfold gOut. f_equal. f_equal. lia. Qed.
Section Line.
Context {LINE_ : Line}.
Lemma wt_quad u : 4*wt u<=wt (S u).
Proof.
 unfold wt. replace (Z.of_nat (2*S u+1)) with (Z.of_nat (2*u+1)+2) by lia.
 replace (Z.of_nat (2*S u+2)) with (Z.of_nat (2*u+2)+2) by lia.
 rewrite !Z.pow_add_r by lia.
 assert (A:0<=muL lam2^Z.of_nat (2*u+1)) by (apply Z.pow_nonneg;unfold muL,lam2;lia).
 assert (B:0<=lam2^Z.of_nat (2*u+2)) by (apply Z.pow_nonneg;unfold lam2;lia).
 revert A B. generalize (muL lam2^Z.of_nat (2*u+1)). generalize (lam2^Z.of_nat (2*u+2)). intros b a A B.
 replace (a*muL lam2^2*(b*lam2^2)) with ((muL lam2^2*lam2^2)*(a*b)) by ring.
 apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;assumption|apply Z.lt_le_incl;reflexivity].
Qed.
Lemma mixed_range u : (S u<=3)%nat -> wt 0<=4*wt (S u)-3*wt u<=wt 4.
Proof.
 intro H. pose proof (wt_mono 0 (S u) ltac:(lia)). pose proof (wt_mono u (S u) ltac:(lia)).
 pose proof (wt_quad (S u)). pose proof (wt_mono (S (S u)) 4 ltac:(lia)). pose proof (wt_pos u). lia.
Qed.
Lemma mixed_div u : (lam2^2 | 4*wt (S u)-3*wt u).
Proof. apply Z.divide_sub_r;apply Z.divide_mul_r;apply wt_div. Qed.
End Line.
