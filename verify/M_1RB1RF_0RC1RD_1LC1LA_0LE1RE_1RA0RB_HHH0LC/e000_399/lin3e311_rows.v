From L3 Require lin3e304_prefix lin3e305_room lin3e305_transfer lin3e311_bits lin3e311_bounds lin3e311_failure lin3e311_kappa lin3e38_lvl lin3e39_inst lin3e40_w4.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e305_room lin3e304_prefix lin3e305_transfer lin3e311_kappa lin3e311_failure lin3e311_bounds lin3e311_bits.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque weight0 kapT lamT row_scale lin3e302_rise.upward lin3e305_rate.depth_unit.
Theorem middle_bounds :
 0<=weight1 /\ 2^1781*weight1<=row_scale 5 1 /\
 row_scale 5 1<=2^1810*weight1 /\ kapT 5 1<=row_scale 5 1.
Proof.
 destruct start_limits as (B & W & D & K).
 assert (P:(0<78)%nat) by (clear;lia).
 split;[exact (weight_nonneg (PL 5 1) (lamT 0) 78 weight0 (lamT_ge 0) B)|].
 split.
 - exact (transfer_step 5 0 78 weight0 2066 1781 P B ltac:(clear;lia)
      ltac:(clear;vm_compute;discriminate) W).
 - split;[|exact (next_constant 5 0 ltac:(clear;lia) K)].
   exact (upward_large 5 0 78 weight0 153 105 2072 1810 P B
     ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)
     (proj1 transfer_bits) (proj2 transfer_bits) ltac:(clear;lia) D).
Qed.
Lemma top_bounds : 0<=weight2 /\ 2^1229*weight2<=row_scale 5 2.
Proof.
 destruct middle_bounds as (B & W & _).
 split.
 - exact (weight_nonneg (PL 5 2) (lamT 1) 18 weight1 (lamT_ge 1) B).
 - exact (transfer_step 5 1 18 weight1 1781 1229 ltac:(clear;lia) B ltac:(clear;lia)
      ltac:(clear;vm_compute;discriminate) W).
Qed.
