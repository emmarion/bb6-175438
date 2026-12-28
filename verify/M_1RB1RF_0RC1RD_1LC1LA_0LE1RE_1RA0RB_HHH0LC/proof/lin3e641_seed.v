From L3 Require Import e221_to_e308_gate e237_to_xx0_contact e305_to_e311_small e311_to_e525_entry e39_to_w48_pow e83_to_e105_model e89_to_e493_accept.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require lin3e27_geo.
Import lin3e27_geo lin3e302_rise lin3e39_inst lin3e305_room lin3e305_transfer lin3e305_rate lin3e223_place lin3e547_product lin3e547_unit
 lin3e549_second lin3e549_curve lin3e549_normal lin3e550_early lin3e83_law lin3e550_gain lin3e92_crossz.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT row_scale basePrice startMass lam3.
Lemma scale_level k : 1<=k -> (3*pK k=23*4^Z.of_nat k-11)%Z.
Proof.
 intro K. pose proof (uK_l k K) as Y. unfold uK in Y. rewrite pK_l. lia.
Qed.
Local Open Scope Z_scope.
Definition covers k i V h :=
 let t:=Z.of_nat h in
 0<V /\ 2^(2*t+16)*lamT i^t*V<=row_scale k i.
Fixpoint bound_age a := match a with O=>9%nat | S b=>(4*bound_age b+12)%nat end.
Lemma age_floor a : (a+7<=bound_age a)%nat.
Proof. induction a;cbn [bound_age];lia. Qed.
Lemma bound_exact a : Z.of_nat (bound_age a)+4=13*4^Z.of_nat a.
Proof.
 induction a as [|a IH];[reflexivity|]. cbn [bound_age].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma covers_start k h : (4<=k)%nat ->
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
Lemma start_rate6 a : 93600*4^Z.of_nat a+6*Z.of_nat a+191<=94208*4^Z.of_nat a.
Proof. induction a as [|a IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. Qed.
Theorem covers_level6 k a : k=(a+6)%nat ->
 covers k 1 (basePrice k) (bound_age (S (S a))).
Proof.
 intro E. apply covers_start;[lia|]. pose proof (scale_level k ltac:(lia)) as H.
 rewrite E,Nat2Z.inj_add,Z.pow_add_r in H by lia.
 pose proof (bound_exact (S (S a))) as B.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in B by lia.
 rewrite E. pose proof (start_rate6 a). lia.
Qed.
