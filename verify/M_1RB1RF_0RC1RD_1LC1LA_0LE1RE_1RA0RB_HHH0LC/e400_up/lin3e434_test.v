From L3 Require lin3e263_age lin3e283_age lin3e302_test lin3e304_many lin3e311_failure lin3e311_small lin3e312_test lin3e390_weights lin3e39_inst lin3e420_clock lin3e434_base lin3e434_bits lin3e434_rows.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e304_many lin3e302_test lin3e311_small lin3e311_failure lin3e283_age lin3e263_age lin3e434_base lin3e434_bits lin3e434_rows lin3e312_test lin3e390_weights lin3e420_clock.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque W0 W1 W2 W3 lamT lin3e305_room.row_scale kapT threshold.
Lemma prices203 :
 fits_weight (lamT 0) (threshold 6 0) W0 419 202 /\
 fits_weight (lamT 1) (threshold 6 1) W1 103 49 /\
 fits_weight (lamT 2) (threshold 6 2) W2 24 11 /\
 fits_weight (lamT 3) (threshold 6 3) W3 4 2.
Proof.
 destruct growth_bits as (A & B & C & D).
 split.
 - destruct start_six as (P & R & _).
   exact (price_small 6 0 419 202 W0 8326 36 ltac:(clear;lia) P ltac:(clear;lia) A ltac:(clear;vm_compute;discriminate) R).
 - split.
   + destruct second_bounds as (P & R & _).
     exact (price_small 6 1 103 49 W1 7561 148 ltac:(clear;lia) P ltac:(clear;lia) B ltac:(clear;vm_compute;discriminate) R).
   + split.
     * destruct third_bounds as (P & R).
       exact (price_small 6 2 24 11 W2 6889 596 ltac:(clear;lia) P ltac:(clear;lia) C ltac:(clear;vm_compute;discriminate) R).
     * destruct fourth_bounds as (P & R).
       exact (price_small 6 3 4 2 W3 5051 2388 ltac:(clear;lia) P ltac:(clear;lia) D ltac:(clear;vm_compute;discriminate) R).
Qed.
Lemma second_miss :
 ~fits_weight (lamT 1) (threshold 6 1) W1 103 50.
Proof.
 destruct second_bounds as (P & _ & R & K).
 exact (price_large 6 1 103 50 W1 205 7398 7588 P ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)
   (proj1 refusal_bits) (proj2 refusal_bits) ltac:(clear;lia) K R).
Qed.
Local Transparent W1 W2 W3.
Local Opaque lin3e302_rise.upward lin3e38_lvl.PL.
Lemma pass1 : pass_weight 6 0 (source fourMode) 592 W0 = W1.
Proof. reflexivity. Qed.
Lemma pass2 : pass_weight 6 1 (source (over fourMode)) 148 W1 = W2.
Proof. reflexivity. Qed.
Lemma pass3 : pass_weight 6 2 (source (over (over fourMode))) 36 W2 = W3.
Proof. reflexivity. Qed.
Theorem six_prices :
 dated_prices 6 0 3 fourMode 592 W0 203.
Proof.
 destruct prices203 as (A & B & C & D).
 cbn [dated_prices]. rewrite pass1.
 change (age fourMode 592) with 148%nat. rewrite pass2.
 change (age (over fourMode) 148) with 36%nat. rewrite pass3.
 split;[intro;exact A|]. split;[intro;exact B|].
 split;[intro;exact C|intro;exact D].
Qed.
Theorem six_refusal :
 ~local_price 6 1 (established 6 1 0) 148 W1 51 /\
 ~dated_prices 6 0 3 fourMode 592 W0 204.
Proof.
 assert (H:~local_price 6 1 (established 6 1 0) 148 W1 51).
 { intro U. apply second_miss. exact (U ltac:(clear;lia)). }
 split;[exact H|]. cbn [dated_prices]. rewrite pass1. intros (_ & Y & _). exact (H Y).
Qed.
