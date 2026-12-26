From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xp0_room lin3xp0_site lin3xp0_threes lin3w26_lean lin3v21_cthree lin3e83_law lin3e220_choice.
From L3 Require lin3b2_rle lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e220_choice lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e368_origin lin3e36_res lin3e456_mar lin3e504_hist lin3e56_memo lin3e659_bound lin3e671_law lin3e699_guard lin3e700_space lin3e707_token lin3e712_rest lin3e714_train lin3e715_saved lin3e716_iter lin3e72_ind lin3e787_stop lin3e91_chain lin3e93_sweep lin3f01_enter lin3f01_site lin3f27_link lin3h97_link lin3i03_meter lin3i08_pass lin3i18_cap lin3i22_rear lin3i47_metfront lin3i48_level lin3i48_shape lin3r_rules lin3v04_pass lin3v05_end lin3v05_step lin3v08_fold lin3v09_site lin3v10_fold lin3v14_cross lin3v14_face lin3v14_size lin3v21_four lin3v21_three lin3v21_threes.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e700_space lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e671_law lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e220_choice lin3e223_place lin3e368_origin lin3e36_res lin3e35_kap lin3e700_space lin3e91_chain lin3e787_stop lin3f01_enter lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e91_chain lin3e700_space lin3e716_iter lin3e712_rest lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation stopPass := lin3v14_face.stopPass.
Local Notation guardsF := lin3v14_face.guardsF.
Local Notation frontF := lin3v14_face.frontF.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation CrossThree := lin3e787_stop.CrossThree.
(* lin3xp0_read: the reading of the pinch's CrossThree with a LEAN head for the WHOLE lean range 15/4 < R <= 5 (R = X/(256*1021 y), X = 2^pK, y = measured k q).
   leanBandX = lin3v21_cthree.leanBandThree with the room in CrossThree's own closing gap (lin3xp0_site.threeRoom) for the six-gap room;
   lean_strip derives it from the stop and R > 15/4 alone (lin3xp0_room.room_three, lin3w26_lean.lean_head): no premise 13 X <= 60*256*1021 y.
   three_reading_strip = lin3v21_cthree.three_reading_pinch_lean with leanBandX: same front F1, same size qeTL. *)
Definition leanBandX n : Prop :=
 let k:=level n in let q:=lastTurn k in let d:=3+2*(q+2) in let h:=18+4*q+2 in
 lin3xp0_site.threeRoom n q /\ lin3v21_three.leanHead n h (S d) /\
 (p4 (P0K k)<=Z.of_N (lin3v21_three.leanGap k (i0K k+(trailIndex k h-2)) (S d)
    (N.of_nat (countM k (firstIndex false (18+4*q)+2) (S (2+d))+3))))%Z.
Theorem lean_strip n : let k:=level n in let q:=lastTurn k in
 7<=k -> lin3e787_stop.chooseStop k q=CrossThree -> (15*256*1021*lin3e699_pin.measured k q<4*2^lin3e83_law.pK k)%Z -> leanBandX n.
Proof.
 intros k q K7 Stop Edge.
 destruct (lin3xp0_room.room_three n K7 Stop) as (Ex & Lg).
 pose proof (lin3w26_lean.lean_head n K7 Stop Edge) as Lh.
 destruct (lin3w26_lean.three_prices n K7) as (_ & _ & _ & _ & _ & Ix).
 fold k q in Ex,Lg,Lh,Ix.
 assert (Ei:i0K k+(trailIndex k (18+4*q+2)-2)=firstIndex false (18+4*q)+2) by (clear - Ix;lia).
 unfold leanBandX. fold k q. cbv zeta. rewrite Ei.
 split;[|split;[exact Lh|exact Lg]].
 unfold lin3xp0_site.threeRoom. cbv zeta. fold k. right.
 replace (S (S (18+4*q))) with (18+4*q+2) by (clear;lia). rewrite Ei. exact Ex.
Qed.
Local Transparent upperP.
Theorem three_reading_strip n rear (src:Q*tape) :
 let m:=S n in let k:=level n in let q:=lastTurn k in let gs:=previousGaps k q in
 k mod 4=2 -> 7<=k -> lin3e787_stop.chooseStop k q=CrossThree -> leanBandX n ->
 4<=lin3v08_fold.uT n -> lin3v21_cthree.qeTL n+length gs+1<=lin3e714_train.limit (upperP k) ->
 lin3f01_site.tailSite n q rear CrossThree src ->
 exists dst,src -[tm]->+ dst /\
  lin3i03_meter.metAt (lin3i08_pass.startMeter m (Fb1R m)) m
   (lin3h97_link.frontS 9 (upperP k) lin3f27_link.F1 (lin3v21_cthree.qeTL n+length gs)) (den rear) dst.
Proof.
 cbv zeta. intros K4 K7 Stop (Gd & Lh & Lr) U4 Lim Ts.
 pose proof (proj1 (lin3e707_token.large_scale (level n) ltac:(lia))) as Big.
 unfold lin3v21_cthree.qeTL,lin3v08_fold.uT in *. cbv zeta in *.
 destruct (lin3xp0_threes.three_exit_strip n (lastTurn (level n)) rear src K4 K7 eq_refl Stop Gd Lh Lr
   (lin3e700_space.room_to_cross n K7) (lin3f01_site.last_room n K7) U4 Ts) as (mid & Run & At).
 destruct (lin3e715_saved.saved_gaps (level n) (lastTurn (level n)) K7) as (_ & Tg).
 assert (P0:128<=upperP (S (S n)+2)).
 { change (S (S n)+2) with (level n). unfold upperP,Pnx,PK. lia. }
 change (upperP (level n)) with (upperP (S (S n)+2)) in Tg,Lim.
 match type of At with lin3i03_meter.metAt _ _ (lin3v04_pass.mergedR _ _ ?a _) _ _ => pose (S0:=a) end.
 assert (Q64:64<=S0) by (unfold S0,PK;lia).
 unfold lin3v04_pass.mergedR in At.
 destruct (lin3i47_metfront.met_entered_any _ (S n) true S0 3 _ _ mid P0 Tg Q64 ltac:(unfold S0;lia)
   (or_introl eq_refl) At) as (dst & R1 & At1).
 exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run R1)|exact At1].
Qed.
