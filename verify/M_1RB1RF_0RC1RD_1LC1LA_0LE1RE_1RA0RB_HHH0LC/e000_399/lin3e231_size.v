From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e17_law.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e51_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3e17_any lin3e190_merge.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e216_room lin3e38_sz lin3e223_place lin3e224_guard lin3e224_cross lin3e38_fin lin3e225_short lin3e225_born lin3d31_death lin3d0_closure lin3e226_train lin3e226_descent lin3e82_word lin3e231_mass lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma incoming_limit ka d y :
 (3<=ka)%nat -> upperOK ka d -> Z.of_nat y<=120*p4 (qHigh ka) ->
 Z.of_nat (upperMass ka d y)<=256*p4 (qHigh ka).
Proof.
 intros K (_ & _ & B & _) Y.
 pose proof (regP2 ka K) as R. fold (upperP ka) in R.
 pose proof (EzR _ R) as A.
 rewrite (KR_R _ R),(UoN_R _ R),(KdC_R _ R) in A.
 pose proof (L_A _ R) as L. pose proof (n_A _ R) as N.
 pose proof (A_big _ R) as P.
 pose proof (lvk2_K ka K) as H.
 destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & D & _).
 pose proof (compare_p4 (upperP ka) (qHigh ka) ltac:(unfold qHigh;lia)) as Q. rewrite !p4_eq in Q.
 unfold upperMass. cbv zeta. rewrite (KR_R _ R). rewrite p4_eq in Y |- *.
 lia.
Qed.
Lemma counter_stop q d B p A t c : collisionData q d B p A t c -> Z.of_nat t<=Z.of_nat B.
Proof.
 intros (W & h & b & L & (_ & _ & _ & _ & V & _) & _). unfold full in V. lia.
Qed.
Lemma token_bound q p W m X k :
 (10<=p<=q)%nat -> length W=S q -> length X=trainExit q p ->
 Z.of_nat m<=256*p4 q+3 ->
 (forall l r,
 cfgR l m (enc (2%nat::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> r)) -[tm]->*
 cfgR l k (lin3e82_word.regP [0%nat] X) (tc t1 *> r)) ->
 exitToken (trainExit q p) (Ew X) X k<=16*p4 (trainExit q p).
Proof.
 intros J L T M A.
 pose proof (absorb_cost _ _ _ _ _ _ L A) as H.
 pose proof (Ew_ub X) as U. rewrite T,<-p4_eq,fourS in U.
 pose proof (mass_formula p) as G. pose proof (lin3e17_law.LpN_Z p) as B.
 rewrite LpN_eq,<-p4_eq,fourS in B.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (compare_p4 p q ltac:(lia)).
 pose proof (compare_p4 (S (S (S (S q)))) (trainExit q p) ltac:(unfold trainExit;lia)) as C.
 rewrite !fourS in C. unfold exitToken. rewrite fourS. lia.
Qed.
