From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e221_start lin3e251_size lin3e254_affine lin3e254_loop lin3e257_budget lin3e259_block lin3e263_age lin3e263_scheme lin3e264_layout lin3e272_lift lin3e274_five lin3e275_five lin3e275_saved lin3e287_level lin3e288_higher lin3e289_clock lin3e292_five lin3e295_lift lin3e296_five lin3e296_guard lin3e296_ready lin3e296_stack.
From L3 Require Import lin3e259_block lin3e264_layout lin3e287_level lin3e295_lift.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e272_lift lin3e254_affine lin3e254_loop.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e274_five lin3e275_five lin3e275_saved lin3e221_start lin3e221_loop lin3e257_budget lin3e263_age lin3e263_scheme lin3e292_five lin3e289_clock lin3e288_higher lin3e296_stack lin3e296_guard lin3e251_size lin3e296_ready.
From Coq Require Import String.
From L3 Require Import lin3e296_five.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque scale256 lin3e251_deposit.front4 shift4 lin3e137_cnt.cntA lin3e254_series.series4 lin3e227_relay.balanceAt full4 summit lin3e264_step.compactInv lin3e289_level.output.
Theorem ready_five_640 :
 exists L R v g c, let top:=brief (full4 5 v g) in
 c0 -[L3]->+ c /\
 ready_at 1 1 true L R 3 12 13 3 14 15 0 8 1 64 top c 100 15 scale256.
Proof.
 destruct bounded_640 as (L & R & r & v & g & xs & a & c & Tail & Len & Bound & H & Path).
 exists L,R,v,g,c. intro top. split;[exact Path|].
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
