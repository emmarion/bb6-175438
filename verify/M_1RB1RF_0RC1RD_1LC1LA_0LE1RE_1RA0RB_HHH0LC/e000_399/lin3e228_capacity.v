From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e92_inv lin3e33_lean lin3e35_hcr lin3e223_place lin3e223_cycle lin3e38_k2.
Local Open Scope nat_scope.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e18_geo lin3e27_geo lin3e38_fin lin3e224_class lin3e224_guard lin3e224_margin lin3e38_up.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma affine_next ka x :
 balanced ka (T4 (crK ka) x) = lam2*balanced ka x+kap2K ka.
Proof.
 apply (proj2 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _)).
 rewrite !factor_balance.
 replace (vv (crK ka) (T4 (crK ka) x)) with (lam2*vv (crK ka) x).
 - ring.
 - pose proof (step_delta (crK ka) x) as E. unfold vv,lam2 in *. lia.
Qed.
Definition checkAt ka i t :=
 gates ka i t /\ margin ka i t /\ largeExp ka i t.
Lemma upper_range ka d :
 upperOK ka d -> d<=M2K ka.
Proof.
 intros (_ & _ & Band & _).
 unfold M2K. apply Z.div_le_lower_bound;[lia|].
 unfold D02K,upperP in Band. lia.
Qed.
Lemma forward_capacity ka i t j :
 (3<=ka)%nat ->
 (forall a, (a<=j)%nat -> checkAt ka (i+8*a) (t+2*a)) ->
 let V:=vL lam2 (kap2K ka) (balanced ka (remT ka i (2+t))) in
 let C:=vL lam2 (kap2K ka) (M2K ka) in
 capL lam2 C V (17*j).
Proof.
 intros K. revert i t. induction j as [|j IH];intros i t H V C.
 - destruct (H 0%nat ltac:(lia)) as (G & M & E). rewrite !Nat.add_0_r in G,M,E.
   pose proof (upper_range _ _ (upper_guard _ _ _ K G M E)) as A.
   unfold capL. change (1*V<=1*C). unfold V,C.
   rewrite !Z.mul_1_l. exact (vL_mono' lam2 ltac:(unfold lam2;lia) _ _ _ A).
 - destruct (H 0%nat ltac:(lia)) as (G & M & E). rewrite !Nat.add_0_r in G,M,E.
   pose proof (upper_guard _ _ _ K G M E) as U.
   assert (P:0<=C).
   { eapply Z.le_trans;[exact (proj2 (proj2 (proj2 U)))|].
     apply (vL_mono' lam2 ltac:(unfold lam2;lia)). exact (upper_range _ _ U). }
   replace (17*S j)%nat with (17*j+17)%nat by lia.
   apply (capL_dn lam2 ltac:(unfold lam2;lia) 17 (proj1 exp_lam2) (proj2 exp_lam2) C V (17*j)%nat P).
   specialize (IH (i+8)%nat (S (S t))).
   assert (L:forall a, (a<=j)%nat -> checkAt ka (i+8+8*a) (S (S t)+2*a)).
   { intros a A. replace (i+8+8*a)%nat with (i+8*S a)%nat by lia.
     replace (S (S t)+2*a)%nat with (t+2*S a)%nat by lia. apply H. lia. }
   specialize (IH L). cbv zeta in IH.
   rewrite (cycle_shift _ _ _ K G),affine_next in IH.
   rewrite (proj1 (vL_aff lam2 ltac:(unfold lam2;lia) _ _ _ ) eq_refl) in IH.
   exact IH.
Qed.
Theorem capacity_guard ka i t j rs :
 (3<=ka)%nat -> (length rs<=17*j)%nat ->
 (forall a, (a<=j)%nat -> checkAt ka (i+8*a) (t+2*a)) ->
 lin3e38_up.capSb lam2 (kap2K ka) (M2K ka) (balanced ka (remT ka i (2+t))) rs=true.
Proof.
 intros K L H. unfold lin3e38_up.capSb. apply Z.leb_le.
 pose proof (forward_capacity ka i t j K H) as C.
 destruct (H 0%nat ltac:(lia)) as (A & M & E). rewrite !Nat.add_0_r in A,M,E.
 pose proof (proj2 (proj2 (proj2 (upper_guard _ _ _ K A M E)))) as P.
 clear H. induction L as [|m L IH].
 - exact C.
 - apply IH. exact (capL_mono lam2 ltac:(unfold lam2;lia) _ _ m P C).
Qed.
