From L3 Require lin3e223_place lin3e27_geo lin3e302_rise lin3e305_rate lin3e305_room lin3e305_transfer lin3e547_product lin3e547_unit lin3e549_curve lin3e549_normal lin3e549_second lin3e550_early lin3e566_law lin3e586_orbit lin3e598_scale lin3e598_upper lin3e83_law lin3e92_crossz.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e27_geo lin3e302_rise lin3e305_room lin3e305_transfer lin3e305_rate.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lamNext lin3e39_inst.lamT lin3e39_inst.kapT row_scale.
From L3 Require Import lin3e223_place lin3e547_product lin3e547_unit lin3e549_second lin3e549_curve lin3e549_normal lin3e550_early lin3e83_law lin3e92_crossz lin3e566_law lin3e586_orbit lin3e598_scale.
Local Open Scope Z_scope.
Local Opaque basePrice startMass lin3e39_inst.lam3 thirdBase.
From L3 Require Import lin3e598_upper.
Local Open Scope Z_scope.
Lemma first_space k : (7<=k)%nat -> 70060+2*Z.of_nat k<=pK k.
Proof.
 intro K. rewrite pK_l. pose proof (uK_l k ltac:(lia)) as Y. unfold uK in Y.
 assert (A:210200+6*Z.of_nat k<=23*4^Z.of_nat k).
 { clear Y. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
 lia.
Qed.
Lemma base_space k : (7<=k)%nat -> 2^69428*basePrice k<=row_scale k 1.
Proof.
 intro K. pose proof (first_space k K).
 pose proof (proj1 (proj2 (proj2 (initial_ratio k ltac:(lia))))) as B.
 pose proof (transfer_step k 0 4 (lam2^8*startMass k) 69565 69428
   ltac:(lia) ltac:(unfold lam2;lia) ltac:(lia) ltac:(change (depth_unit 0) with 1;lia)
   (seed_scale k 69565 ltac:(lia) ltac:(lia) ltac:(lia))) as A.
 pose proof (regular_transfer k 0) as D.
 change (upward (upperP k) lam2 4 (lam2^8*startMass k)=1*basePrice k) in D.
 rewrite Z.mul_1_l in D. rewrite <-D. exact A.
Qed.
Theorem more_budget k : (7<=k)%nat ->
 2^60000*totalR (firstAccount k)<=row_scale k 3.
Proof.
 intro K. pose proof (third_positive k K) as B.
 refine (child_scale k 2 60000 (thirdBase k) (Z.lt_le_incl _ _ B) ltac:(lia) _).
 pose proof (base_positive k ltac:(lia)) as V.
 exact (child_scale k 1 67540 (basePrice k) (Z.lt_le_incl _ _ V) ltac:(lia) (base_space k K)).
Qed.
