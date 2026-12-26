From L3 Require lin3e39_ncfz lin3e40_lvg lin3e503_direct lin3e522_pattern lin3e537_digit lin3e537_single lin3e9_inv lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque btoks.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e9_unit.
Local Open Scope Z_scope.
Local Opaque lin3r13_psi.psi.
From L3 Require Import lin3e503_direct lin3e537_single lin3e537_digit lin3e39_ncfz lin3e9_unit lin3e40_lvg lin3e522_pattern.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma next_tests P h c l k lo M D r :
 (4<=P)%nat -> LvG ucb3 P h c l k lo M false h D ->
 lo<=r<=M -> r mod mZ h=c ->
 single_land P (Z.to_N r) /\ merge_test P D r.
Proof.
 intros H (_ & _ & Cl & L & Land & _ & E & W & B & D0 & U & _ & _ & _ & G) X R.
 pose proof (Land _ R X) as A.
 split;[exact (proj1 (single_iff P (Z.to_N r) ltac:(lia)) A)|].
 exact (any_pattern P H (KR P) D eq_refl E B _ h h c r Cl ltac:(lia) A G ltac:(lia) R W).
Qed.
