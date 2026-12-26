From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e202_blank lin3e202_five lin3e221_loop lin3e221_start lin3e251_size lin3e254_affine lin3e254_loop lin3e255_depth lin3e257_budget lin3e257_measured lin3e259_block lin3e263_age lin3e263_scheme lin3e264_layout lin3e268_profile lin3e272_lift lin3e274_five lin3e275_five lin3e283_live lin3e283_request lin3e284_shelf lin3e287_level lin3e288_higher lin3e289_clock lin3e292_five lin3e295_lift lin3e296_five lin3e296_guard lin3e296_ready lin3e296_stack lin3e298_depth lin3e305_after lin3e306_link lin3e307_lag lin3e312_dates lin3e328_opening lin3e329_fourth lin3e41_fin lin3e41_tow.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e202_five lin3e41_tow lin3e41_fin lin3e255_depth lin3e259_block lin3e263_scheme lin3e264_layout lin3e268_profile lin3e257_measured lin3e221_start lin3e202_blank lin3e263_age lin3e257_budget lin3e137_cnt lin3e283_live lin3e283_request lin3e287_level lin3e284_shelf lin3e295_lift lin3e272_lift lin3e254_affine lin3e254_loop lin3e251_size lin3e274_five lin3e275_five lin3e292_five lin3e289_clock lin3e288_higher lin3e296_stack lin3e296_guard lin3e296_ready lin3e296_five lin3e298_depth lin3e312_dates lin3e306_link lin3e305_after lin3e307_lag lin3e328_opening lin3e329_fourth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque scale256 lin3e251_deposit.front4 shift4 cntA lin3e254_series.series4 lin3e227_relay.balanceAt full4 summit lin3e264_step.compactInv lin3e289_level.output.
Local Opaque cntA lin3e289_level.cost lin3e289_level.output.
Local Opaque lin3e264_forecast.predict higher.
Local Opaque cntA DatedInv full4 scale256 higher.
Section Bottom.
Variables (src:Q*tape) (L:side).
Hypothesis Inlet : open_at 1 (N.to_nat rear) lin3e202_blank.beyond src L.
Theorem with_ready_five_640 :
 exists R v g c, let top:=brief (full4 5 v g) in
 src -[L3]->+ c /\
 ready_at 1 1 true L R 3 12 13 3 14 15 0 8 1 64 top c 100 15 scale256.
Proof.
 destruct (with_bounded_640 src L Inlet) as (R & r & v & g & xs & a & c & Tail & Len & Bound & H & Path).
 exists R,v,g,c. intro top. split;[exact Path|].
 assert (T:dated created 3 top).
 { split;[change (0<3);lia|]. split;reflexivity. }
 assert (M:extraCount 1 64=1) by (vm_compute;reflexivity).
 destruct (ready_stack 1 count5 L R r 32 17 xs a v 3 2 (full4 5 v g) c 3 3 14 15 0 8 64 1
   ltac:(clear;lia) ltac:(clear;lia) M eq_refl eq_refl Len (proj1 (full_shape _ _ _)) T H) as [Entry Eq].
 destruct (fourth_tests 5 scale256 v g 0 ltac:(clear;lia) (proj1 H) (conj enough_scale last_separation5)
   (proj1 Bound) (proj2 Bound) lifts_at_five) as [Pay Test].
 unfold ready_at. cbv zeta. rewrite no_top_visit.
 split;[exact M|]. split;[reflexivity|]. split;[exact (proj2 (proj2 sync_examples))|].
 split;[intros i I0;exact (three_rows_five i ltac:(lia))|].
 split;[clear;lia|]. split;[clear;lia|]. split;[clear;lia|].
 split;[exact full_window|]. split;[exact (Nat.le_trans 768 1024 count5 ltac:(clear;lia) room1024)|].
 split;[exact room_contact|]. split;[exact I|].
 change (summit 2 (table_at (level 1) 3 12 13 3 14 15 0)
   (established 8 1 1) 64 (currentR (level 1) 8 64) 15=shift4 5 2 v) in Eq.
 rewrite Eq.
 split;[exact Pay|]. split;[exact Test|]. split;[exact sizes_five|].
 exact (conj Entry Tail).
Qed.
Theorem with_five_contact_input :
 exists R v g c, let top:=brief (full4 5 v g) in
 src -[L3]->+ c /\
 forall depth, 7<=depth ->
 lin3e298_depth.ReturnBlock depth /\ 3<=depth /\ 15<turns depth /\
 ready_at 1 1 true L R 3 12 13 3 14 15 0 8 1 64 top c 100 15 scale256.
Proof.
 destruct with_ready_five_640 as (R & v & g & c & Run & Ready).
 exists R,v,g,c. intro top. split;[exact Run|]. intros depth D.
 destruct (fits_seven depth D) as [K I0].
 exact (conj (proj2 (each_depth depth K)) (conj K (conj I0 Ready))).
Qed.
Theorem with_five_entry :
 let ds:=shelf (lowD 5 3) (d3K 5 12 13 3) (higher 5 14 15 0) 1 in
 exists R R' start top c mid dst,
 src -[L3]->+ c /\ c -[L3]->+ mid /\
 DatedInv 1 (cntA 2 true) L R ds 8 (delayed 8 1 1 1) 80 start mid /\
 mid -[L3]->+ dst /\ src -[L3]->+ dst /\
 DatedInv 1 (cntA 2 true) L R' ds 8 (delayed 8 1 1 2) 144 top dst.
Proof.
 intro ds.
 destruct with_five_contact_input as (Rt & v & g & c & Run & Ready).
 destruct (Ready 7 (le_n _)) as (_ & K & I0 & E).
 assert (Look:long_enough 8 1 1 1 100) by (change (3260<=3503);exact (Nat.le_add_r 3260 243)).
 destruct (three_rows_five 2 (le_n _)) as [Reg Gates].
 destruct (train_horizon 7 1 1 1 true L Rt 3 12 13 3 14 15 0 8 1 64
   (brief (full4 5 v g)) c 100 15 scale256 K I0 E (le_n 1) Look Reg Gates)
   as (_ & _ & Budget & _ & _ & R & mid & h & _ & P & First & _ & _ & _ & _ & _ & _ & _ &
       dst & Path & Both & End).
 assert (D:TowD ds).
 { exact (shelf_ok 1 true 144 8 1 14 15 0 3 12 13 3 1 (entry_count 1 1 1) Budget). }
 pose proof (set_lag 1 (cntA 2 true) L _ 3 (d3K 5 12 13 3) (higher 5 14 15 0)
    1 8 1 144 _ dst 1 2 D End) as Last.
 exists R. do 3 eexists. exists c,mid,dst.
 exact (conj Run (conj P (conj First (conj Path (conj (progress_trans _ _ _ _ Run Both) Last))))).
Qed.
End Bottom.
