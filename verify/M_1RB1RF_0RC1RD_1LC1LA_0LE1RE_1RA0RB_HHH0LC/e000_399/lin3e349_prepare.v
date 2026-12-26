From BusyCoq Require Helper Individual62.
From L3 Require lin3b2_rle lin3e221_loop lin3e221_start lin3e249_room lin3e251_size lin3e254_affine lin3e254_loop lin3e257_budget lin3e259_block lin3e263_age lin3e263_scheme lin3e264_layout lin3e272_lift lin3e274_five lin3e275_five lin3e287_level lin3e288_higher lin3e289_clock lin3e292_five lin3e295_lift lin3e296_five lin3e296_guard lin3e296_ready lin3e296_stack lin3e328_opening lin3e93_sweep lin3m2_ahalf.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3b2_rle lin3e93_sweep lin3e249_room lin3e259_block lin3e263_scheme lin3e264_layout lin3e221_start lin3e263_age lin3e257_budget lin3m2_ahalf lin3e287_level lin3e295_lift lin3e272_lift lin3e254_affine lin3e254_loop lin3e251_size lin3e274_five lin3e275_five lin3e292_five lin3e289_clock lin3e288_higher lin3e296_stack lin3e296_guard lin3e296_ready lin3e296_five lin3e328_opening.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque scale256 lin3e251_deposit.front4 shift4 lin3e137_cnt.cntA lin3e254_series.series4 lin3e227_relay.balanceAt full4 summit lin3e264_step.compactInv lin3e289_level.output.
Local Opaque lin3e137_cnt.cntA lin3e289_level.cost lin3e289_level.output.
Local Opaque lin3e268_profile.higher.
Local Opaque lin3e137_cnt.cntA lin3e283_live.DatedInv full4 scale256 lin3e268_profile.higher.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Definition Horizon R r v g xs a c :=
 WOv (final5 scale256) *> 0inf=den R 0inf /\
 List.length xs=8 /\ (p4 scale256<=3*Z.of_nat g /\ Z.of_nat g<=96*p4 scale256)%Z /\
 Stack4 1 count5 320 625 154 38 bottom5 R r 32 17 xs a v 3 2 (full4 5 v g) c.
Definition feed64 := summit 2 (table_at 5 3 12 13 3 14 15 0)
 (established 8 1 1) 64 (currentR 5 8 64) 15.
Theorem prepare R r v g xs a c :
 Horizon R r v g xs a c ->
 let top:=brief (full4 5 v g) in
 feed64=shift4 5 2 v /\
 ready_at 1 1 true bottom5 R 3 12 13 3 14 15 0 8 1 64 top c 100 15 scale256.
Proof.
 intros (Tail & Len & Bound & H) top.
 assert (T:dated created 3 top).
 { split;[change (0<3);lia|]. split;reflexivity. }
 assert (M:extraCount 1 64=1) by (vm_compute;reflexivity).
 destruct (ready_stack 1 count5 bottom5 R r 32 17 xs a v 3 2 (full4 5 v g) c 3 3 14 15 0 8 64 1
   ltac:(clear;lia) ltac:(clear;lia) M eq_refl eq_refl Len (proj1 (full_shape _ _ _)) T H) as [Entry Eq].
 destruct (fourth_tests 5 scale256 v g 0 ltac:(clear;lia) (proj1 H) (conj enough_scale last_separation5)
   (proj1 Bound) (proj2 Bound) lifts_at_five) as [Pay Test].
 split;[exact Eq|].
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
