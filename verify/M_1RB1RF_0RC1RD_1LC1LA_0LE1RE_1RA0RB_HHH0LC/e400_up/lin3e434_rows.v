From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e305_room lin3e304_prefix lin3e305_transfer lin3e311_kappa lin3e311_failure lin3e434_base lin3e434_bits lin3e434_sharp.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque W0 W1 W2 W3 row_scale kapT lamT.
Theorem second_bounds :
 0<=W1 /\ 2^7561*W1<=row_scale 6 1 /\ row_scale 6 1<=2^7588*W1 /\ kapT 6 1<=row_scale 6 1.
Proof.
 destruct start_six as (B & W & D & K).
 assert (P:(0<318)%nat) by (clear;lia).
 split;[exact (weight_nonneg (PL 6 1) (lamT 0) 318 W0 (lamT_ge 0) B)|].
 split.
 - exact (transfer_step 6 0 318 W0 8326 7561 P B ltac:(clear;lia)
      ltac:(clear;vm_compute;discriminate) W).
 - split;[|exact (next_constant 6 0 ltac:(clear;lia) K)].
   exact (upward_large 6 0 318 W0 633 107 8332 7588 P B
     ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)
     (proj1 transfer_bits) (proj2 transfer_bits) ltac:(clear;lia) D).
Qed.
Lemma third_bounds : 0<=W2 /\ 2^6889*W2<=row_scale 6 2.
Proof.
 destruct second_bounds as (B & W & _).
 split;[exact (weight_nonneg (PL 6 2) (lamT 1) 78 W1 (lamT_ge 1) B)|].
 exact (transfer_step 6 1 78 W1 7561 6889 ltac:(clear;lia) B ltac:(clear;lia)
      ltac:(clear;vm_compute;discriminate) W).
Qed.
Lemma fourth_bounds : 0<=W3 /\ 2^5051*W3<=row_scale 6 3.
Proof.
 destruct third_bounds as [B W].
 split;[exact (weight_nonneg (PL 6 3) (lamT 2) 18 W2 (lamT_ge 2) B)|].
 exact (priced_transfer 6 2 18 W2 596 6889 5051 ltac:(clear;lia)
   (proj1 (proj2 (proj2 growth_bits))) ltac:(clear;lia) B ltac:(clear;lia)
   ltac:(clear;vm_compute;discriminate) W).
Qed.
