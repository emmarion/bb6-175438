From BusyCoq Require Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e227_upper lin3e257_gate lin3e257_measured lin3e259_block lin3e268_profile lin3e283_live lin3e283_request lin3e283_scheme lin3e284_shelf lin3e287_level lin3e288_higher lin3e288_profile lin3e289_level lin3e307_dates lin3e312_cut lin3e313_five lin3e313_travel lin3e314_clock lin3e314_nine lin3e314_row lin3e315_nine lin3e316_wide lin3e317_dated lin3e318_depth lin3e318_path lin3e318_probe lin3e318_select lin3e318_three lin3e41_fin lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e41_fin lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e227_upper lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e257_measured lin3e314_clock lin3e283_request lin3e137_cnt lin3e317_dated lin3e307_dates lin3e289_level lin3e284_shelf lin3e268_profile lin3e287_level lin3e313_travel lin3e313_five lin3e315_nine lin3e288_profile lin3e288_higher lin3e314_row lin3e314_nine lin3e312_cut.
Local Open Scope Z_scope.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
From L3 Require Import lin3e318_depth lin3e318_select lin3e318_three lin3e318_probe lin3e318_path.
Local Open Scope nat_scope.
Definition row5 := d3K 5 12 13 3.
Definition stack5 := shelf (lowD 5 3) row5 (higher 5 14 15 0) 1.
Definition stamp5 := delayed 8 1 1 2.
Definition cut5 := choice row5 middle_cash 24.
Definition out5 top := output 5 3 12 13 3 14 15 0 8 1 1 2 144 top 51.
Local Opaque DatedInv cntA currentR lin3e313_peel.next_cash reject_height output choice decision at_choice returned.
Theorem from_entry l Rt top c :
 DatedInv 1 (cntA 2 true) l Rt stack5 8 stamp5 144 top c ->
 let ss:=rows_at stack5 stamp5 195 (currentR 5 8 195) (out5 top) in
 decision row5 middle_cash 24 /\
 exists mid row dst, c -[L3]->+ mid /\
 DatedInv 1 (cntA 2 true) l Rt stack5 8 stamp5 195 (out5 top) mid /\
 mid -[L3]->+ row /\ at_target rejected_row stack5 ss 1 Rt row /\
 row -[L3]->* dst /\ at_choice row5 middle_cash 24 1 stack5 ss Rt dst /\
 ((tollL (dP row5)<=outR row5 middle_cash cut5)%Z ->
   returned 1 (cntA 2 true) l Rt 2 (standard 5 3 3 0) 8 stamp5 195 (out5 top) mid 0 cut5).
Proof.
 intros T ss.
 destruct (proj2 (lin3e318_depth.all_depths 9 ltac:(clear;lia))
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
   destruct (Y (wide_middle 5 12 13 3 ltac:(clear;lia)) (middle_rapid 5 12 13 3 ltac:(clear;lia)))
     as (Dec & (row & dst & Q & At & Path & Cut) & Paid).
   split;[exact Dec|]. exists mid,row,dst.
   exact (conj P (conj End (conj (trip_one mid row Q) (conj At
          (conj Path (conj Cut (Paid 0 eq_refl))))))).
Qed.
