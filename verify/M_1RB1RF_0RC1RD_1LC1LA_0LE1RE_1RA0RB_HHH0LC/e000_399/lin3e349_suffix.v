From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e221_start lin3e251_size lin3e259_block lin3e281_clear lin3e283_live lin3e283_request lin3e284_period lin3e287_level lin3e288_group lin3e288_profile lin3e290_sizes lin3e292_choose lin3e293_walk lin3e297_offer lin3e298_table lin3e299_loose lin3e306_gap lin3e319_cut lin3e328_opening lin3e336_front lin3e341_stored lin3e344_word lin3e346_dated lin3e347_join lin3e347_word lin3e348_amount lin3e348_five lin3e348_row lin3e349_answer lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e259_block lin3e283_live lin3e283_request lin3e287_level lin3e284_period lin3e288_profile lin3e251_size.
From Coq Require Import String.
From L3 Require Import lin3e319_cut lin3e38_lvl lin3e328_opening lin3e221_start lin3e341_stored lin3e290_sizes lin3e298_table lin3e346_dated lin3e281_clear lin3e347_word lin3e348_row lin3e348_amount lin3e297_offer lin3e288_group lin3e348_five lin3e347_join lin3e293_walk lin3e292_choose lin3e349_answer lin3e336_front lin3e344_word lin3e299_loose lin3e306_gap.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque terminal_input lin3e268_profile.higher table_at currentR lin3e137_cnt.cntA DatedInv lin3e290_peak.fits_at new_offer price121.
Lemma offer_step R v mid :
 DatedInv 1 count5 bottom5 R stack5 8 stamp80 80 v mid ->
 sized 2 D5 stamp80 80 (currentR 5 8 80) 64 ->
 loaded high5 v -> paid_window high5 scale256 v ->
 let D:=table_at (level 1) 3 12 13 3 14 15 0 in
 let z:=delayed 8 1 1 1 in let t:=16*1+cycle_length 1 in
 price121 (new_offer (D (S 1)) (terminal_input (S 1) D z t (currentR (level 1) 8 t)) v).
Proof.
 intros H F L W. cbv zeta. pose proof (offer80 bottom5 R v mid H F L W) as M.
 unfold feed5,D5,standard,stamp80,high5 in M.
 unfold table_at at 1. cbn [profile]. exact M.
Qed.
Lemma solve_suffix o u R :
 short_gap outer5 u -> afterWord o (sizeAt o (S outer5) scale256)=den R 0inf ->
 o=false -> price121 u ->
 rest_classes last_one (runsZ outer5 [loose outer5 u] R).
Proof.
 intros Gap W -> E. destruct sizes121 as (H & L & A & B).
 exact (close_tail _ scale256 _ _ H L (exact121 u Gap E) W A B).
Qed.
Lemma response_fields v g z :
 window4 scale256 (S (Pnx (PL 5 3))) (snd (result64 v g)-2)%N ->
 paid_window high5 scale256 (empty_top z (snd (result64 v g))).
Proof. exact (fun H=>H). Qed.
