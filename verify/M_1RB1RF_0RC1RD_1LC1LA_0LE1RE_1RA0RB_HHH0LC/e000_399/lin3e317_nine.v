From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e257_measured lin3e259_block lin3e268_profile lin3e283_live lin3e283_request lin3e284_shelf lin3e287_level lin3e288_higher lin3e288_profile lin3e289_level lin3e307_dates lin3e312_cut lin3e313_five lin3e314_clock lin3e314_nine lin3e314_row lin3e315_run lin3e316_place lin3e316_turn lin3e316_wide lin3e317_dated lin3e317_depth lin3e317_one lin3e38_up lin3e41_fin lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_fin lin3e38_up.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_place lin3e221_loop lin3e259_block lin3e283_live lin3e316_turn lin3e257_measured lin3e314_clock lin3e317_one lin3e283_request lin3e137_cnt lin3e317_dated lin3e307_dates lin3e289_level lin3e284_shelf lin3e268_profile lin3e287_level lin3e313_five lin3e315_run lin3e317_depth lin3e288_profile lin3e288_higher lin3e314_row lin3e314_nine lin3e312_cut.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque DatedInv cntA currentR lin3e313_peel.next_cash reject_height output place_guard.
Theorem nine_return l Rt top c :
 let z:=delayed 8 1 1 2 in
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) (higher 5 14 15 0) 1 in
 let out:=output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51 in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 place_guard (d3K 5 12 13 3) middle_cash 14 ->
 exists mid, c -[tm]->+ mid /\
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 195 out mid /\
 returned 1 (cntA 2 true) l Rt 2 (standard 5 3 3 0) 8 z 195 out mid 0 14.
Proof.
 intros z ds out T Guard.
 destruct (proj2 (lin3e317_depth.all_depths 9 ltac:(clear;lia))
    1 true l Rt 3 12 13 3 14 15 0 8 1 1 1 top c 63
    (le_n 5) ltac:(clear;lia) ltac:(change (63<=64);clear;lia)
    ltac:(change (63<64);clear;lia) (fun i I0=>three_rows_five i (le_S _ _ I0)) T)
   as [[All _]|[q [_ [Good [Bad [_ Rest]]]]]].
 - exfalso. exact (proj1 (proj2 first_miss) (All 52 ltac:(clear;lia))).
 - pose proof (unique_cut q (Good q (le_n _)) Bad) as E. subst q.
   destruct Rest as (_ & mid & [[J _]|P] & End & Y);[discriminate|].
   pose proof (proj1 (selected_middle l Rt top c T)) as H.
   change (reject_height 2 (table_at (level 1) 3 12 13 3 14 15 0) (delayed 8 1 1 2)
     (cycle_at 1 1 2+51) (currentR (level 1) 8 (cycle_at 1 1 2+51))=1) in H.
   rewrite H in Y.
   exists mid. refine (conj P (conj End (Y 0 14 eq_refl _))).
   split;[exact (wide_middle 5 12 13 3 ltac:(clear;lia))|].
   split;[change (14<=24);clear;lia|exact Guard].
Qed.
Lemma leftover st : length (rsOf st)=24 -> length (rsOf (remaining st 14))=10.
Proof.
 destruct st as [[[xs G] a] b]. change (length xs=24 -> length (skipn 14 xs)=10).
 rewrite skipn_length. intros ->. reflexivity.
Qed.
Theorem nine_reset l Rt top c :
 let z:=delayed 8 1 1 2 in let d:=lowD 5 3 in let f:=d3K 5 12 13 3 in
 let ds:=shelf d f (higher 5 14 15 0) 1 in
 DatedInv 1 (cntA 2 true) l Rt ds 8 z 144 top c ->
 place_guard f middle_cash 14 ->
 exists st es ts dst, length (rsOf (remaining st 14))=10 /\ c -[tm]->+ dst /\
 DatedInv 1 (cntA 2 true) l (changed f middle_cash st 14 es ts Rt)
    [d] 8 z 196 (carry_top d z 195 (currentR 5 8 195)) dst.
Proof.
 intros z d f ds T G.
 destruct (nine_return l Rt top c T G) as (mid & P & _ & es & low & st & ts & dst & _ & _ & _ & M & Run & End).
 exists st,es,ts,dst. exact (conj (leftover st M) (conj (progress_trans _ _ _ _ P Run) End)).
Qed.
