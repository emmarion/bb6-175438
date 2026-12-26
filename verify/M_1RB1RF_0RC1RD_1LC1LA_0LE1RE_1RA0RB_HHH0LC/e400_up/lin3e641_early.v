From L3 Require lin3e549_gate lin3e550_early lin3e550_first lin3e555_order lin3e565_seed lin3e565_tail lin3e566_law lin3e597_cut lin3e639_limit lin3e641_rate lin3e641_seed.
From Coq Require Import Arith Lia ZArith NArith List.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lin3e27_geo.lamNext lin3e39_inst.lamT lin3e39_inst.kapT lin3e305_room.row_scale.
From L3 Require Import lin3e550_early lin3e566_law.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lin3e39_inst.lam3 lin3e566_weight.childWeight thirdBase.
From L3 Require Import lin3e555_order lin3e639_limit lin3e641_seed.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e641_rate.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.capital lin3e634_seed.next_input lin3e570_row.rowPrice lin3e566_weight.childWeight.
From L3 Require Import lin3e549_gate lin3e597_cut lin3e565_tail lin3e565_seed lin3e550_first.
Local Open Scope nat_scope.
Lemma third_credit k a : k=a+7 ->
 covers k 2 (thirdBase k) (bound_age (S (S a))).
Proof. intro E. exact (covers_regular k 1 _ (S (S a)) (covers_level k a E)). Qed.
Local Open Scope Z_scope.
Lemma to_price l V t h j :
 2<=l -> (j<=h)%nat -> gainAt l h j*V<t -> priceTest l t (l^Z.of_nat h*V) j.
Proof.
 intros L J H. unfold priceTest. unfold gainAt in H.
 apply (proj1 (Z.mul_lt_mono_pos_l _ _ _ (Z.pow_pos_nonneg l (Z.of_nat j) ltac:(lia) ltac:(lia)))) in H.
 replace (l^Z.of_nat h) with (l^Z.of_nat j*l^Z.of_nat (h-j)).
 - eapply Z.le_lt_trans;[|exact H]. apply Z.eq_le_incl. ring.
 - rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Local Open Scope nat_scope.
Lemma early_limit k a x : k=a+7 -> firstPrice k x ->
 S (bound_age (S (S (S a))))<=x.
Proof.
 intros E X. apply (proj1 (X (bound_age (S (S (S a)))))). apply safe_second;[lia|].
 pose proof (scale_level k ltac:(lia)) as H.
 rewrite E,Nat2Z.inj_add,Z.pow_add_r in H by lia.
 pose proof (bound_exact (S (S (S a)))) as B.
 rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in B by lia.
 rewrite E. pose proof (start_rate a). lia.
Qed.
Lemma room_next x a : S (bound_age (S a))<=x -> S (bound_age a)<=thirdLength x.
Proof.
 cbn [bound_age]. intro H. pose proof (third_tail x ltac:(lia)). unfold thirdDate in *. lia.
Qed.
Theorem third_room k a x y :
 k=a+7 -> firstPrice k x -> thirdLimit k x y ->
 S (bound_age (S (S a)))<=thirdLength x /\ S (bound_age (S a))<=thirdLength y.
Proof.
 intros E X (_ & _ & T).
 pose proof (room_next x _ (early_limit k a x E X)) as U.
 split;[exact U|]. apply room_next.
 apply (proj1 (T _ U)).
 exact (to_price _ _ _ (bound_age (S (S a))) (bound_age (S (S a))/2) third_growth ltac:(apply Nat.div_le_upper_bound;lia)
   (covered_price k 2 _ _ _ ltac:(lia) (third_credit k a E) (le_n _))).
Qed.
