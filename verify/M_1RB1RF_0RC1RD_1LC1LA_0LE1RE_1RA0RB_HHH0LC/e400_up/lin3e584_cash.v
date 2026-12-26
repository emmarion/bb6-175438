From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e579_age lin3e572_step lin3e565_seed lin3e565_tail lin3e579_speed lin3e572_depth lin3e579_capital lin3e583_block lin3e583_depth lin3e566_weight lin3e302_positive lin3e578_four lin3e573_guard lin3e573_third lin3e574_hit lin3e567_base lin3e568_cut lin3e550_first lin3e576_lower lin3e437_six lin3e554_source lin3e584_plan.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma route_cash I x y :
 routeLink I x y -> 1<=limit y ->
 cash y=childWeight (dP (desc x)) (dlam (desc x)) (cash x).
Proof.
 intros ((P & L & K) & E & _ & R & _ & _ & _ & _ & B & _) U.
 pose proof (route_ready _ _ 0 R (B 0 ltac:(lia)) (B 1 U)) as A.
 pose proof (start_mass _ _ A) as H.
 rewrite (start_payment _ _ A) in H.
 unfold cash,capital. rewrite E,L,K. exact H.
Qed.
Lemma route_positive I x y :
 routeLink I x y -> 1<=limit y -> (0<=cash x)%Z -> (0<=cash y)%Z.
Proof.
 intros T U C. rewrite (route_cash _ _ _ T U).
 destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & B & _).
 pose proof (proj1 (proj2 (route_lv _ _ _ (B 0 ltac:(lia))))) as L.
 unfold childWeight.
 apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (factor_pos _ _ L))|].
 apply Z.mul_nonneg_nonneg;[unfold muL;lia|].
 apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact C].
Qed.
Lemma route_aligned I x y i :
 routeLink I x y -> 1<=limit y -> dlam (desc x)=lamT i ->
 S (dh (desc y))<=speed i*3 -> enoughAge (desc y) (base y) 0.
Proof.
 intros T U L H. unfold enoughAge. rewrite Z.pow_0_r,Z.mul_1_l.
 change ((cash y mod mZ (dh (desc y)))%Z=0%Z).
 rewrite (route_cash _ _ _ T U),L. unfold childWeight.
 pose proof (scale_age i 3 (dh (desc y)) (cash x) H) as F.
 rewrite Z.mul_mod,(Z.mul_mod (muL _) _ _) by (pose proof (mZ_pos (dh (desc y)));lia).
 change (Z.of_nat 3) with 3%Z in F. rewrite F,Z.mul_0_r,Zmod_0_l,Z.mul_0_r,Zmod_0_l. reflexivity.
Qed.
Theorem initial_cash k x y I D q :
 60<=k -> firstPrice k x -> firstThird k x y -> nextHeight k+3<=I ->
 let f:=planned k y D q 0 in
 (0<=cash f)%Z /\ (S (dh (desc f))<=speed 2*3 -> enoughAge (desc f) (base f) 0).
Proof.
 intros K X Y B. rewrite initial_plan.
 pose proof (third_link k x y I K X Y B) as L.
 assert (H:1<=limit (fourthData k y)).
 { change (1<=thirdLength y). pose proof (proj1 (third_interval k x y K X Y)).
   pose proof (proj2 (third_tail y ltac:(lia))) as B0. unfold thirdDate in B0. lia. }
 split.
 - apply (cash_positive I _ _ L H). unfold cash.
   change (0<=capital (highD k) (nextBase (secondD k) (initialUpper k)))%Z.
   rewrite (actual_third k x K X). pose proof (proj2 (third_initial_band k x K X)) as A. exact A.
 - apply (cash_aligned I _ _ 2 L H). reflexivity.
Qed.
