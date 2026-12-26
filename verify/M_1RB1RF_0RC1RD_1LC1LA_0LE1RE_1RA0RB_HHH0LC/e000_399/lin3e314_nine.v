From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e259_block lin3e283_scheme lin3e283_live lin3e283_request lin3e268_profile lin3e137_cnt lin3e257_measured lin3e284_shelf.
Import ListNotations.
From L3 Require Import lin3e312_root lin3e312_cut lin3e289_level lin3e288_higher lin3e288_profile lin3e313_column lin3e314_here lin3e314_clock lin3e314_depth.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque DatedInv cntA located reject_height target block_prices currentR output.
Lemma unique_cut q : block_prices 5 8 1 1 144 q ->
 ~block_prices 5 8 1 1 144 (S q) -> q=51.
Proof.
 rewrite !five_cutoff. lia.
Qed.
Theorem nine l Rt top c :
 let D:=standard 5 3 3 0 in let z:=delayed 8 1 1 2 in
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) (higher 5 14 15 0) 1 in
 let out:=output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51 in
 let r:=currentR 5 8 195 in let ss:=rows_at ds z 195 r out in
 let h:=reject_height 2 D z 195 r in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 h<=2 /\ exists mid, c -[tm]->+ mid /\
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 195 out mid /\
 located (target h D z 195 r) h ds ss Rt mid.
Proof.
 intros D z ds out r ss h T.
 destruct (proj2 (proj2 (all_depths 9 ltac:(clear;lia)))
    1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 63
    (le_n 5) ltac:(clear;lia) ltac:(change (63<=64);clear;lia)
    ltac:(change (63<64);clear;lia) (fun i I0=>three_rows_five i (le_S _ _ I0)) T)
   as [[All _]|[q [_ [Good [Bad [_ Rest]]]]]].
 - exfalso. exact (proj1 (proj2 first_miss) (All 52 ltac:(clear;lia))).
 - pose proof (unique_cut q (Good q (le_n _)) Bad) as E. subst q.
   destruct Rest as (B & mid & [[J _]|P] & End);[discriminate|].
   split;[exact B|]. exists mid. exact (conj P End).
Qed.
