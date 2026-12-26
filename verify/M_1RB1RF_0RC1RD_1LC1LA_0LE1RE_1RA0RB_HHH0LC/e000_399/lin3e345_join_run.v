From BusyCoq Require Individual62 TM.
From L3 Require lin3e206_single lin3e221_loop lin3e221_start lin3e283_live lin3e313_five lin3e316_turn lin3e319_cut lin3e322_return lin3e324_schedule lin3e325_five lin3e327_plan lin3e328_opening lin3e329_single lin3e330_five lin3e334_five lin3e337_depth lin3e337_keep lin3e338_six lin3e338_stack lin3e343_return lin3e343_return_run.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e319_cut lin3e313_five lin3e221_loop lin3e316_turn lin3e283_live.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e322_return lin3e325_five lin3e221_start lin3e324_schedule lin3e327_plan lin3e328_opening.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation L3 := (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Local Opaque DatedInv lin3e259_block.currentR lin3e137_cnt.cntA lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice changed lin3e316_place.place_guard.
Local Opaque lin3e323_base.RootInv five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA.
From L3 Require Import lin3e329_single lin3e206_single lin3e330_five.
Local Open Scope nat_scope.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left.
Local Opaque lin3e334_record.emitted prefix5.
Local Opaque lin3e96_ind.nnL lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS.
From L3 Require Import lin3e334_five lin3e337_keep lin3e337_depth lin3e338_stack lin3e338_six lin3e343_return.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque tail5 all6 Keep leftover rest_row lin3e316_place.behind lin3e341_back.Back.
Theorem at_payment Rt top src : c0 -[L3]->+ src ->
 DatedInv 1 count5 bottom5 Rt stack5 8 stamp5 144 top src ->
 exists dst R st es ts,
 PaidBack st es ts (out5 top) /\
 all6 (below_six (changed row5 middle_cash st 14 es ts Rt)) R /\ c0 -[L3]->+ dst /\
 single 2 actualFb 3 g5 [] (runs5 placed5 R) dst.
Proof.
 intros Start H.
 destruct (lin3e343_return_run.paid_return bottom5 Rt top src H) as (st & es & ts & entry & M & Q & D).
 pose proof (progress_trans _ _ _ _ Start Q) as P.
 set (base:=below_six (changed row5 middle_cash st 14 es ts Rt)).
 pose proof (keep_root 1 count5 bottom5 _ 3 8 stamp5 196 post196 entry
    prefix5 (tail5 base) eq_refl (empty_stack base) D) as R.
 destruct (tracked_depth 6 ltac:(clear;lia)
    1 count5 bottom5 3 8 prefix5 (tail5 base) (all6 base) 196 entry 5 1953 1737 108 433 1739 five_plan
    ltac:(clear;lia) ltac:(clear;change (5<8);lia) (rows_ready base) split5 (final_row base) fit_last
    ltac:(clear;lia) eq_refl (proj1 plan_size) eq_refl tail_count eq_refl eq_refl
    tail_price plan_ok R) as (dst & Run & End).
 destruct End as (R0 & Near & End).
 rewrite (proj2 plan_size) in End.
 exists dst,R0,st,es,ts. split;[exact M|].
 split; [exact Near|]. split; [exact (progress_trans _ _ _ _ P Run)|].
 apply (retain_single 2 actualFb 3 g5 (runs5 placed5 R0) dst eq_refl ltac:(clear;lia)).
 rewrite last_index. unfold g5,runs5,h5,f5,placed5. change (level 1) with 5 in End.
 unfold bottom5 in End. unfold actualFb. exact End.
Qed.
Local Opaque single all6 lin3e316_place.behind below_six lin3e336_front.rest_classes PaidBack.
