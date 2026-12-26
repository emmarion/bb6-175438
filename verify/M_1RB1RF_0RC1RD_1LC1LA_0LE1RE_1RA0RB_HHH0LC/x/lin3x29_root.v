From L3 Require lin3e223_place lin3e27_geo lin3e309_factors lin3e38_fin lin3e38_k2 lin3e547_product lin3e547_unit lin3e697_power lin3h68_root lin3w08_occ lin3w08_root.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin lin3e223_place lin3e309_factors lin3e547_product lin3e547_unit lin3e697_power lin3h68_root.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow.
Local Opaque startMass limitMass.
Local Notation contactL := lin3w08_occ.contactL.
Theorem below_even k a c : (7<=k)%nat -> 0<=c -> 100*(muL lam2*lam2)<=3596*c -> paired^Z.of_nat a*c*startMassL true k<=limitMass k ->
 contactL k (2*S a)<=9*root_power k.
Proof.
 intros K C0 Mc H. pose proof (lin3w08_occ.contact_mass k (2*S a) K) as E. rewrite (proj1 (paid_pair (S a))) in E.
 destruct (lin3w08_occ.size_top k K) as [[K0 K1] T]. rewrite lin3w08_occ.limit_form in H. pose proof (start_positive true k ltac:(lia)) as SP.
 assert (P:0<=paired^Z.of_nat a) by (apply Z.pow_nonneg;exact lin3w08_root.paired_pos).
 assert (R:0<root_power k) by exact (proj1 (initial_ratio k ltac:(lia))).
 assert (A:100*(paired^Z.of_nat (S a)*startMassL true k)<=3596*(paired^Z.of_nat a*c*startMassL true k)).
 { replace (paired^Z.of_nat (S a)) with (paired^Z.of_nat a*paired) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
   apply (Z.le_trans _ (paired^Z.of_nat a*(3596*c)*startMassL true k)).
   - replace (100*(paired^Z.of_nat a*paired*startMassL true k)) with (paired^Z.of_nat a*(100*paired)*startMassL true k) by (generalize (paired^Z.of_nat a) (startMassL true k) paired;clear;intros;ring).
     apply Z.mul_le_mono_nonneg_r;[clear - SP;lia|]. apply Z.mul_le_mono_nonneg_l;[exact P|]. unfold paired. exact Mc.
   - apply Z.eq_le_incl. generalize (paired^Z.of_nat a) (startMassL true k). clear. intros. ring. }
 rewrite <-E in A. unfold vL in A. revert A H T. generalize (paired^Z.of_nat a*c*startMassL true k).
 generalize (Z.of_nat (upperP k)) (Nat2Z.is_nonneg (upperP k)). unfold lam2.
 generalize (contactL k (2*S a)) (kap2K k) (M2K k) (root_power k) K0 K1 R. clear. intros x kp M R K0 K1 R0 p P0 w A H T.
 assert (A1:100*(68317413375*x+kp)<=3596*(68317413375*M+kp)) by lia. assert (A2:4*M<=R) by lia. lia.
Qed.
