From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e223_place lin3e472_room lin3e584_plan lin3e653_start lin3e697_seven lin3e698_second lin3e702_case lin3e719_law lin3e727_after lin3e729_inner lin3e729_law lin3e729_outer lin3e730_pass lin3e734_first lin3e735_blank lin3e735_third lin3e736_fourth lin3e738_frame lin3e738_fund lin3e739_frame lin3e743_room lin3e757_law lin3e758_meter lin3e759_carry lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e93_sweep lin3e20_zone lin3e584_plan lin3e472_room lin3e653_start lin3e730_pass lin3e729_outer lin3e729_law lin3e697_seven lin3e702_case lin3e719_law lin3e727_after lin3e738_frame lin3e698_second lin3e729_inner lin3e734_first lin3e735_third lin3e735_blank lin3e736_fourth lin3e738_fund lin3e739_frame.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e727_object.scanning runsZ lin3e584_row.profile amount savedP looseSize preservedEdge childExact beforeTwo.
Local Opaque lin3e671_law.rootDate afterTwo baseRear lin3e570_row.rowFund lin3e729_slots.oldSlots afterThird atChild fourthRear.
From L3 Require Import lin3e758_meter lin3e759_carry lin3e757_law lin3e743_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque tracked lin3e684_advance.afterSweep lin3e756_wide.Wide.
Definition atSecond cap w R v :=
 tracked cap 4 10 false (Pnx (upperP 7)) (afterTwo 3 3484 3391) (rowBase 7 (baseRear 7 w R)) v.
Theorem keep_follow_rows cap w R mid v :
 let P:=Pnx (savedP 7) in
 preservedEdge 7 0 w R -> childExact 7 w -> mid -[tm]->+ v -> atSecond cap w R v ->
 exists dst,mid -[tm]->+ dst /\ tracked cap 4 15 true P looseSize (runsZ P (List.tl w) R) dst.
Proof.
 intros P Old Ch Y End. unfold atSecond in End.
 pose proof (proj1 root_seven) as D.
 assert (M:horizonX 7 mod 4=0) by (rewrite (proj1 second_seven);reflexivity).
 destruct (keep_read_original cap 3 3484 3391 (baseRear 7 w R) v (le_n 7) (eq_sym D)
   lin3e702_case.lower_seven wide_seven M End) as (v1 & S1 & E1).
 destruct seven_dates as (E & L & J).
 destruct (keep_from_base cap 7 4 (afterSlots 3 3484 3391) w R v1 (le_n 7) E L J room_seven_third E1) as (v2 & S2 & E2).
 destruct fourth_dates as (E3 & L3 & D3).
 destruct (keep_to_child cap 4 7 afterThird w R v2 (le_n 7) E3 L3 D3 child_room E2) as (v3 & S3 & E4).
 destruct (keep_saved_pass cap 4 7 13 atChild w R v3 (le_n 7) Old Ch (proj1 staged_seven) (proj2 staged_seven) E4)
   as (dst & Step & Out).
 exists dst. split;[|exact Out].
 exact (progress_evstep_trans _ _ _ _ Y (evstep_trans _ _ _ _ S1 (evstep_trans _ _ _ _ S2 (evstep_trans _ _ _ _ S3 Step)))).
Qed.
Definition secondBudget :=
 forall r w R mid,c0 -[tm]->+ mid -> pricedEdge 7 true finalQ r w R ->
 preservedEdge 7 0 w R -> childExact 7 w -> beforeTwo 3 (baseRear 7 w R) mid ->
 exists v,mid -[tm]->+ v /\ atSecond (p4 (altitude 8 2-7)) w R v.
Theorem rows_from_second : secondBudget -> RowsBudget.
Proof.
 intros B r w R mid Run Price Old Ch Entry.
 destruct (B r w R mid Run Price Old Ch Entry) as (v & Y & S0).
 destruct (keep_follow_rows _ w R mid v Old Ch Y S0) as (dst & P & End).
 assert (D:looseSize+16<=altitude 8 2).
 { pose proof loose_size. pose proof (proj2 next_prices). lia. }
 exists dst. split;[exact P|].
 exact (release (altitude 8 2) _ 4 15 true _ _ _ _ ltac:(lia) D (Z.le_refl _) End).
Qed.
