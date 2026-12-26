From L3 Require lin3e223_place lin3e27_geo lin3e302_rise lin3e305_rate lin3e305_room lin3e305_transfer lin3e39_inst lin3e547_product lin3e547_unit lin3e549_curve lin3e549_normal lin3e549_second lin3e550_early lin3e550_gain lin3e639_limit lin3e83_law.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e302_rise lin3e39_inst lin3e305_room lin3e305_transfer lin3e305_rate.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lamNext lamT kapT row_scale.
From L3 Require Import lin3e223_place lin3e547_product lin3e547_unit lin3e549_second lin3e549_curve lin3e549_normal lin3e550_early lin3e83_law.
Local Open Scope Z_scope.
Local Opaque basePrice startMass lam3 lin3e566_weight.childWeight lin3e566_law.thirdBase.
From L3 Require Import lin3e550_gain lin3e639_limit.
Local Open Scope Z_scope.
Definition covers k i V h :=
 let t:=Z.of_nat h in
 0<V /\ 2^(2*t+16)*lamT i^t*V<=row_scale k i.
Fixpoint bound_age a := match a with O=>9%nat | S b=>(4*bound_age b+12)%nat end.
Lemma bound_exact a : Z.of_nat (bound_age a)+4=13*4^Z.of_nat a.
Proof.
 induction a as [|a IH];[reflexivity|]. cbn [bound_age].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma covers_start k h : (7<=k)%nat ->
 150*Z.of_nat h+2*Z.of_nat k+648<=pK k ->
 covers k 1 (basePrice k) h.
Proof.
 intros K U. pose proof (base_positive k ltac:(lia)) as B.
 split;[exact B|]. set (t:=Z.of_nat h) in *.
 pose proof (transfer_step k 0 4 (lam2^8*startMass k) (150*t+153) (150*t+16)
   ltac:(lia) ltac:(pose proof (proj1 (proj2 (proj2 (initial_ratio k ltac:(lia)))));unfold lam2;lia)
   ltac:(lia) ltac:(change (depth_unit 0) with 1;lia)
   (seed_scale k (150*t+153) ltac:(lia) ltac:(lia) ltac:(lia))) as A.
 pose proof (regular_transfer k 0) as D.
 change (upward (upperP k) lam2 4 (lam2^8*startMass k)=1*basePrice k) in D.
 rewrite Z.mul_1_l in D. change (2^(150*t+16)*upward (upperP k) lam2 4 (lam2^8*startMass k)<=row_scale k 1) in A. rewrite D in A.
 eapply Z.le_trans;[|exact A]. apply Z.mul_le_mono_nonneg_r;[lia|].
 replace (150*t+16) with ((2*t+16)+148*t) by ring.
 rewrite (Z.pow_add_r 2 (2*t+16)),(Z.pow_mul_r 2 148) by lia.
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|apply Z.pow_le_mono_l].
 change (0<=lam3<=2^148). pose proof high_scale. lia.
Qed.
Lemma start_rate a :
 374400*4^Z.of_nat a+6*Z.of_nat a+197<=376832*4^Z.of_nat a.
Proof.
 induction a as [|a IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem covers_level k a : k=(a+7)%nat ->
 covers k 1 (basePrice k) (bound_age (S (S (S a)))).
Proof.
 intro E. apply covers_start;[lia|]. pose proof (scale_level k ltac:(lia)) as H.
 rewrite E,Nat2Z.inj_add,Z.pow_add_r in H by lia.
 pose proof (bound_exact (S (S (S a)))) as B.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in B by lia.
 rewrite E. pose proof (start_rate a). lia.
Qed.
