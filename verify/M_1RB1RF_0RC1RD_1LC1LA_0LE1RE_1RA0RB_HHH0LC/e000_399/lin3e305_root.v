From L3 Require lin3e224_class lin3e224_guard lin3e227_relay lin3e228_capacity lin3e27_geo lin3e38_fin lin3e38_k2 lin3e40_w4.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e40_w4 lin3e224_class lin3e224_guard lin3e38_fin lin3e228_capacity lin3e227_relay.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque balanced kap2K lin3e92_inv.remT vL M2K.
Lemma last_weight ka i t j :
 (3<=ka)%nat ->
 (forall a, (a<=j)%nat -> checkAt ka (i+8*a) (t+2*a)) ->
 lam2^Z.of_nat j*vL lam2 (kap2K ka) (balanceAt ka i t)<=vL lam2 (kap2K ka) (M2K ka).
Proof.
 intro K. assert (L:2<=lam2) by exact (lamT_ge 0).
 unfold balanceAt. revert i t. induction j as [|j IH];intros i t H.
 - destruct (H 0%nat ltac:(lia)) as (G & M & E). rewrite !Nat.add_0_r in G,M,E.
   rewrite Z.pow_0_r,Z.mul_1_l. apply vL_mono';[exact L|].
   exact (upper_range _ _ (upper_guard _ _ _ K G M E)).
 - destruct (H 0%nat ltac:(lia)) as (G & M & E). rewrite !Nat.add_0_r in G,M,E.
   assert (T:forall a,(a<=j)%nat -> checkAt ka (i+8+8*a) (S (S t)+2*a)).
   { intros a A. replace (i+8+8*a)%nat with (i+8*S a)%nat by lia.
     replace (S (S t)+2*a)%nat with (t+2*S a)%nat by lia. apply H. lia. }
   specialize (IH _ _ T). rewrite (cycle_shift _ _ _ K G),affine_next in IH.
   rewrite (proj1 (vL_aff lam2 L _ _ _) eq_refl) in IH.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   rewrite (Z.mul_comm lam2 (_^_)),<-Z.mul_assoc. exact IH.
Qed.
Local Transparent vL.
Lemma sufficient_bits j k r M X E :
 0<=r -> 0<=k -> 0<=M -> M<=X -> 0<=E -> E+1<=35*Z.of_nat j ->
 lam2^Z.of_nat j*vL lam2 k r<=vL lam2 k M ->
 2^E*vL lam2 k r<=lam2*X.
Proof.
 intros R K B D F W H.
 assert (L:2^35<=lam2) by (unfold lam2;lia).
 assert (Y:2^(E+1)<=lam2^Z.of_nat j).
 { eapply Z.le_trans;[apply Z.pow_le_mono_r;[lia|exact W]|].
   rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l;lia. }
 assert (V:k<=vL lam2 k r) by (unfold vL;nia).
 assert (U:k<=2^E*vL lam2 k r).
 { assert (1<=2^E) by (apply (Z.pow_le_mono_r 2 0);lia). nia. }
 assert (T:2^(E+1)*vL lam2 k r<=vL lam2 k M).
 { eapply Z.le_trans;[|exact H]. apply Z.mul_le_mono_nonneg_r;lia. }
 rewrite Z.pow_add_r,Z.pow_1_r in T by lia.
 unfold vL at 2 in T. nia.
Qed.
