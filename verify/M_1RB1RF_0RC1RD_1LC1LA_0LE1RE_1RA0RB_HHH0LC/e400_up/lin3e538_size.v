From L3 Require lin3e252_range lin3e39_inst lin3e508_dist lin3e511_scale lin3e522_turn lin3e522_width lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e508_dist lin3e511_scale lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap.
From L3 Require Import lin3e93_sweep.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e223_place.upperP lin3e230_cost.thirdGap.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap.
From L3 Require Import lin3e39_inst lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3 lin3e237_amount.budget3.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e237_amount.budget3 lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3.
From L3 Require Import lin3e522_turn lin3e522_width lin3e252_range lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lift4 lam3.
Definition multiplier := 10+(lam3-1)*lift4 0.
Definition scaled4 d j := multiplier*stretched d j.
Definition width4 d j := (ageWidth d j+400)%nat.
Lemma factor_limit : 1<=multiplier<=p4 400.
Proof. vm_compute. split;discriminate. Qed.
Lemma scale_bound4 d j :
 1<=scaled4 d j /\ 65536*scaled4 d j<=p4 (width4 d j).
Proof.
 destruct factor_limit as [A B]. destruct (stretched_bound d j) as [L U].
 unfold scaled4,width4. rewrite quad_plus. split;[nia|].
 replace (65536*(multiplier*stretched d j)) with (65536*stretched d j*multiplier) by ring.
 apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma factors4 d j : (15|scaled4 d j) /\ (p4 (spanT d)|scaled4 d j).
Proof.
 destruct (stretched_shape d j) as [A B].
 unfold scaled4. split;apply Z.divide_mul_r;assumption.
Qed.
