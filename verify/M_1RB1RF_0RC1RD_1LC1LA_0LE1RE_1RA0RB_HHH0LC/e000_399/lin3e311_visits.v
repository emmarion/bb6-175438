From L3 Require lin3e302_test lin3e304_many lin3e311_bits lin3e311_bounds lin3e311_failure lin3e311_rows lin3e311_small lin3e39_inst.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e304_many lin3e302_test lin3e311_small lin3e311_failure lin3e311_bounds lin3e311_bits lin3e311_rows.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque weight0 weight1 weight2 kapT lamT lin3e305_room.row_scale lin3e302_rise.upward threshold.
Theorem middle_early n a : (n<=24)%nat -> (a<=11)%nat ->
 fits_weight (lamT 1) (threshold 5 1) weight1 n a.
Proof.
 intros N A. destruct middle_bounds as (U & B & _).
 exact (price_small 5 1 n a weight1 1781 148 ltac:(clear;lia) U
  ltac:(clear;lia) (proj1 visit_bits) ltac:(clear -N A;lia) B).
Qed.
Theorem top_early n a : (n<=4)%nat -> (a<=2)%nat ->
 fits_weight (lamT 2) (threshold 5 2) weight2 n a.
Proof.
 intros N A. destruct top_bounds as [U B].
 exact (price_small 5 2 n a weight2 1229 596 ltac:(clear;lia) U
  ltac:(clear;lia) (proj2 visit_bits) ltac:(clear -N A;lia) B).
Qed.
Theorem middle_late :
 ~fits_weight (lamT 1) (threshold 5 1) weight1 24 12.
Proof.
 destruct middle_bounds as (U & _ & B & K).
 exact (price_large 5 1 24 12 weight1 47 1775 1810 U
   ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)
   (proj1 refusal_bits) (proj2 refusal_bits) ltac:(clear;lia) K B).
Qed.
