From L3 Require lin3e20_zone lin3e27_geo lin3e302_slope lin3e305_poly lin3e305_room lin3e311_factor lin3e38_lvl lin3e39_inst lin3e39_sz lin3e40_w4 lin3e41_fin lin3e42_fast lin3e566_weight.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e302_slope lin3e39_inst lin3e39_sz lin3e40_w4 lin3e41_fin lin3e38_lvl lin3e42_fast lin3e20_zone lin3e305_poly lin3e305_room lin3e311_factor lin3e566_weight.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale.
Lemma charge_bound l x p k :
 2<=l -> 0<=p -> 24*p+32<=x -> k<=l*x ->
 spread l*((l-1)*(18*p+166+64*x)+10*k) <= 2^20*x^3*l^3*lamNext l^2*l^3.
Proof.
 intros L P X K. pose proof (spread_size l L) as [U V].
 assert (D:(l-1)*(18*p+166+64*x)+10*k<=90*l*x) by nia.
 eapply Z.le_trans with (32*l^3*(90*l*x)).
 - eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact U|exact D]|].
   apply Z.mul_le_mono_nonneg_r;[nia|exact V].
 - replace (32*l^3*(90*l*x)) with (2880*x*l^3*1*l) by ring.
   pose proof (lamNext_ge l L).
   assert (T:x<=x^3) by (replace x with (x^1) at 1 by ring;apply Z.pow_le_mono_r;lia).
   assert (G:l<=l^3) by (replace l with (l^1) at 1 by ring;apply Z.pow_le_mono_r;lia).
   apply Z.mul_le_mono_nonneg;[nia| |lia|exact G].
   apply Z.mul_le_mono_nonneg;[nia| |lia|nia].
   apply Z.mul_le_mono_nonneg;lia.
Qed.
Local Transparent row_scale.
Lemma child_floor k i V :
 (3<=k)%nat -> kapT k i<=row_scale k i -> 0<V ->
 let P:=PL k (S i) in
 vL (lamT (S i)) (kapT k (S i)) (9*Z.of_nat (Pnx P)+111)<=childWeight P (lamT i) V.
Proof.
 intros K A B P. pose proof (lamT_ge i) as L.
 pose proof (regA_PL k (S i) K) as R. fold P in R.
 pose proof (wide_size P (proj1 R)) as H.
 pose proof (cost_all P R) as C.
 unfold row_scale in A. fold P in A.
 unfold childWeight,vL. rewrite Z.add_comm,kapT_S,lamT_S,kapLv_form. fold P.
 fold (spread (lamT i)).
 replace (9*Z.of_nat (Pnx P)+111-4-CONL P) with
    (18*Z.of_nat P+166+64*4^Z.of_nat P) by (unfold Pnx;lia).
 eapply Z.le_trans;[exact (charge_bound (lamT i) (4^Z.of_nat P) (Z.of_nat P) (kapT k i) L ltac:(lia) ltac:(lia) A)|].
 apply Z.mul_le_mono_nonneg.
 - pose proof (lamNext_ge _ L). repeat apply Z.mul_nonneg_nonneg;try (apply Z.pow_nonneg);lia.
 - exact (factor_floor P _ L).
 - apply Z.pow_nonneg;lia.
 - assert (U:1<=muL (lamT i)) by (unfold muL;lia).
   rewrite (Z.mul_comm (muL _) _),<-Z.mul_assoc.
   apply (Z.le_trans _ (lamT i^3*1));[lia|].
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|nia].
Qed.
