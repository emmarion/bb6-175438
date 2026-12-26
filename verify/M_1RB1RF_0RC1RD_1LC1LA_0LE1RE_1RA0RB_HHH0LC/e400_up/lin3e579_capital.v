From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e27_geo lin3e39_inst lin3e41_tow lin3e573_order lin3e579_age lin3e577_block lin3e577_depth lin3e579_speed lin3e572_depth lin3e566_weight lin3e302_positive.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition cash x := capital (desc x) (base x).
Lemma linked_cash I x y :
 wideLink I x y -> 1<=limit y ->
 cash y=childWeight (dP (desc x)) (dlam (desc x)) (cash x).
Proof.
 intros ((P & L & K) & E & _ & R & _ & _ & _ & _ & B & _) U.
 pose proof (wide_ready _ _ 0 R (B 0 ltac:(lia)) (B 1 U)) as A.
 pose proof (start_mass _ _ A) as H.
 rewrite (start_payment _ _ A) in H.
 unfold cash,capital. rewrite E,L,K. exact H.
Qed.
Lemma cash_positive I x y :
 wideLink I x y -> 1<=limit y -> (0<=cash x)%Z -> (0<=cash y)%Z.
Proof.
 intros T U C. rewrite (linked_cash _ _ _ T U).
 destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & B & _).
 pose proof (proj1 (proj2 (wide_lv _ _ _ (B 0 ltac:(lia))))) as L.
 unfold childWeight.
 apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (factor_pos _ _ L))|].
 apply Z.mul_nonneg_nonneg;[unfold muL;lia|].
 apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|exact C].
Qed.
Lemma cash_aligned I x y i :
 wideLink I x y -> 1<=limit y -> dlam (desc x)=lamT i ->
 S (dh (desc y))<=speed i*3 -> enoughAge (desc y) (base y) 0.
Proof.
 intros T U L H. unfold enoughAge. rewrite Z.pow_0_r,Z.mul_1_l.
 change ((cash y mod mZ (dh (desc y)))%Z=0%Z).
 rewrite (linked_cash _ _ _ T U),L. unfold childWeight.
 pose proof (scale_age i 3 (dh (desc y)) (cash x) H) as F.
 rewrite Z.mul_mod,(Z.mul_mod (muL _) _ _) by (pose proof (mZ_pos (dh (desc y)));lia).
 change (Z.of_nat 3) with 3%Z in F. rewrite F,Z.mul_0_r,Zmod_0_l,Z.mul_0_r,Zmod_0_l. reflexivity.
Qed.
