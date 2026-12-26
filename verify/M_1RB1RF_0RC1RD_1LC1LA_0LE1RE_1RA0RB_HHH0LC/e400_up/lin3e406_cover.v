From BusyCoq Require Individual62.
From L3 Require lin3e111_item lin3e123_chk lin3e123_data lin3e123_tg lin3e330_five lin3e332_result lin3e332_shape lin3e333_frozen lin3e333_marker lin3e334_five lin3e335_join lin3e336_front lin3e342_fold lin3e342_mix lin3e358_cover lin3e395_five lin3e406_items lin3e406_range lin3e51_sweepv perf04_lp.
From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e137_cnt.cntA lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice lin3e316_turn.changed lin3e316_place.place_guard.
Local Opaque lin3e323_base.RootInv lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA.
From L3 Require Import lin3e330_five.
Local Open Scope nat_scope.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left.
Local Opaque lin3e334_record.emitted lin3e324_schedule.prefix5.
Local Opaque lin3e96_ind.nnL lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS.
From L3 Require Import lin3e334_five lin3e336_front lin3e335_join lin3e332_result lin3e333_frozen lin3e123_tg lin3e51_sweepv lin3e111_item lin3e123_chk lin3e342_mix lin3e342_fold lin3e333_marker lin3e123_data lin3e332_shape.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Local Opaque lin3e330_generate.start_gap fgap fsize first_gap placed5 known5 runs5.
From L3 Require Import lin3e395_five lin3e358_cover lin3e406_items lin3e406_range.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Lemma aligned_mod b R its rr : rr=itemsV its (remainder5 placed5 R) ->
 Forall2 inItB its (map toIt known5) ->
 rest_classes after_word R -> range_mod 3%Z level_price 2 b rr (N.to_nat 16411559).
Proof.
 intros -> H (os & gs & g & D & F & S).
 set (a:=XO (OB (fsize 5) (fgap 5 h5 f5 placed5))).
 assert (J:remainder5 placed5 R=itemsV ((XM first_gap::a::os)++[XO (OA gs g)]) 0inf).
 { unfold remainder5. rewrite frozen_obj,D. apply two_items. }
 rewrite J,<-itemsV_app,app_assoc.
 rewrite <-end_mark.
 apply (marked_fold 2 b (aligned 0%Z) r5_ss 16411559 (its++XM first_gap::a::os) gs g count5_ok eq_refl).
 - rewrite perf04_lp.lp3_eq. pose proof aligned_check as K. rewrite forallb_forall in K.
   exact (K 0%Z ltac:(left;reflexivity)).
 - exact (proj1 length_tests).
 - exact (proj1 (proj2 length_tests)).
 - exact (proj2 (proj2 length_tests)).
 - exact (aligned_fz 0%Z).
 - rewrite split_aligned,map_app. apply Forall2_app;[exact H|].
 constructor; [exact actual_marker|]. constructor;[exact actual_frozen|exact F].
 - exact S.
 - lia.
Qed.
