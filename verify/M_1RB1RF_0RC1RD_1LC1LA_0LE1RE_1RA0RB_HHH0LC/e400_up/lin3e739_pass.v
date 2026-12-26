From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e653_start lin3e671_law lin3e697_seven lin3e698_blank lin3e698_second lin3e702_case lin3e706_shape lin3e719_law lin3e727_object lin3e728_ends lin3e728_guard lin3e729_inner lin3e729_law lin3e729_outer lin3e730_join lin3e734_first lin3e735_blank lin3e735_third lin3e736_fourth lin3e738_frame lin3e738_fund lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e653_start lin3e671_law lin3e730_join lin3e729_outer lin3e729_law lin3e698_blank lin3e697_seven lin3e702_case lin3e706_shape lin3e719_law lin3e727_object lin3e728_guard lin3e728_ends lin3e738_frame lin3e698_second lin3e729_inner lin3e734_first lin3e735_third lin3e735_blank lin3e736_fourth lin3e738_fund.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque scanning runsZ lin3e584_row.profile lin3e584_plan.amount savedP looseSize preservedEdge childExact beforeTwo.
Local Opaque rootDate lin3e727_after.afterTwo baseRear lin3e570_row.rowFund lin3e729_slots.oldSlots afterThird atChild fourthRear.
Theorem follow_rows w R mid :
 let P:=Pnx (savedP 7) in
 preservedEdge 7 0 w R -> childExact 7 w -> beforeTwo 3 (baseRear 7 w R) mid ->
 exists dst,mid -[tm]->+ dst /\ scanning 4 15 true P looseSize (runsZ P (List.tl w) R) dst.
Proof.
 intros P Old Ch X.
 pose proof (proj1 root_seven) as D.
 assert (Z:12<=rootDate 7 /\ rootDate 7 mod 4=3 /\ endsFit 7 (rootDate 7)).
 { rewrite D. split;[lia|]. split;[vm_compute;reflexivity|exact fit_seven]. }
 destruct (through_second 3 _ mid 3484 (le_n 7) X (proj1 prices_seven)
   lin3e702_case.lower_seven wide_seven eq_refl seven_left (proj1 Z)
   (proj1 (proj2 Z)) (proj2 (proj2 Z))) as (v & Y & Base & End).
 change (level 3) with 7 in End. rewrite D in End.
 assert (M:horizonX 7 mod 4=0) by (rewrite (proj1 second_seven);reflexivity).
 destruct (read_original 3 3484 3391 (baseRear 7 w R) v (le_n 7) (eq_sym D)
   lin3e702_case.lower_seven wide_seven M End) as (v1 & S1 & E1).
 destruct seven_dates as (E & L & J).
 destruct (from_base 7 4 (afterSlots 3 3484 3391) w R v1 (le_n 7) E L J room_seven_third E1) as (v2 & S2 & E2).
 destruct fourth_dates as (E3 & L3 & D3).
 destruct (to_child 4 7 afterThird w R v2 (le_n 7) E3 L3 D3 child_room E2) as (v3 & S3 & E4).
 destruct (saved_pass 4 7 13 atChild w R v3 (le_n 7) Old Ch (proj1 staged_seven) (proj2 staged_seven) E4)
   as (dst & Step & Out).
 exists dst. split;[|exact Out].
 exact (progress_evstep_trans _ _ _ _ Y (evstep_trans _ _ _ _ S1 (evstep_trans _ _ _ _ S2 (evstep_trans _ _ _ _ S3 Step)))).
Qed.
