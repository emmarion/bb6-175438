From L3 Require lin3e221_loop lin3e221_start lin3e259_block lin3e283_live lin3e283_request lin3e284_period lin3e287_level lin3e288_profile lin3e290_sizes lin3e298_table lin3e300_group lin3e319_cut lin3e328_opening lin3e341_stored lin3e346_dated lin3e346_reset lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e259_block lin3e283_live lin3e283_request lin3e287_level lin3e284_period lin3e288_profile.
From Coq Require Import String.
From L3 Require Import lin3e319_cut lin3e38_lvl lin3e328_opening lin3e221_start lin3e341_stored lin3e290_sizes lin3e300_group lin3e298_table lin3e346_reset lin3e346_dated.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque terminal_input lin3e268_profile.higher table_at.
Local Opaque currentR lin3e137_cnt.cntA DatedInv new_top lin3e290_peak.fits_at Reserve.
Lemma charge_step R v mid :
 DatedInv 1 count5 bottom5 R stack5 8 stamp80 80 v mid ->
 sized 2 D5 stamp80 80 (currentR 5 8 80) 64 ->
 let D:=table_at (level 1) 3 12 13 3 14 15 0 in
 let z:=delayed 8 1 1 1 in let t:=16*1+cycle_length 1 in
 Reserve (PL 5 3) (new_top (D (S 1)) (terminal_input (S 1) D z t (currentR (level 1) 8 t)) v).
Proof.
 intros H F. cbv zeta. pose proof (charge80 bottom5 R v mid H F) as M.
 unfold feed5,D5,standard,stamp80,high5 in M.
 unfold table_at at 1. cbn [profile]. exact M.
Qed.
