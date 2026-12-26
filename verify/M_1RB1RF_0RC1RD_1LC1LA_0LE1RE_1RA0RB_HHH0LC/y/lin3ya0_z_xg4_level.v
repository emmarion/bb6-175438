(* lin3ya0_z_xg4_level: lin3xg4_level, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e395_band lin3e573_order lin3e9_unit lin3ex6_open lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3ex6u_fast lin3ya0_z_ex6u_fast lin3ex6u_s_four lin3ya0_z_ex6u_s_four lin3ex6u_s_lean lin3ya0_z_ex6u_s_lean lin3ex6u_s_lift lin3ya0_z_ex6u_s_lift lin3ex6u_s_pass lin3ya0_z_ex6u_s_pass lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3v20_lfour lin3w10_line lin3xs6_z_w10_line lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3w48_c_y01h_three lin3ya0_z_w48_c_y01h_three lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_mid lin3x07_cross lin3xs6_z_x07_cross lin3x07_four lin3xs6_z_x07_four lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site lin3x08_ready lin3xs6_z_x08_ready lin3x10_leanroot lin3x28_full lin3xs6_z_x28_full lin3x31_empty lin3x31_line lin3xs6_z_x31_line lin3x32_frame lin3xs6_z_x32_frame lin3x32_line lin3xs6_z_x32_line lin3x32_one lin3xs6_z_x32_one lin3x38_three lin3xs6_z_x38_three lin3x91_num lin3ya0_z_x91_num lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e223_place.
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free.
From L3 Require Import lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xe1_wire lin3xe5_root lin3ya0_z_xe5_root lin3xe5_num lin3ya0_z_xe5_num lin3xe5_level lin3ya0_z_xe5_level lin3xf2_orbit lin3xf2_level lin3xg4_num lin3ya0_z_xg4_num lin3xg4_step.
From L3 Require Import lin3xf2_free lin3xs6_z_xf2_free lin3xf2_num lin3ya0_z_xf2_num.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xg4_level.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation gfront := lin3i42_link.gfront.
Local Notation qeTwo := lin3x03_ltwo.qeTwo.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation twoTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n))))).
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation dt := lin3ex6u_y01h_rows.dt.
Local Notation dt2 := lin3ex6u_y01h_rows.dt2.
Local Notation Mf := lin3ex6u_y01h_rows.Mf.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3xs6_z_x07_short.qeShort.
Local Notation lineEntry := lin3xs6_z_x32_frame.lineEntry.
Local Notation emptyFront := lin3x31_line.emptyFront.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Theorem stop_pass N r : 9<=level N -> level N mod 4=1 -> lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r)=true -> passStop (lS r)=true -> stopT N r=true ->
 exists fr0 qe,lin3xs6_z_x07_site.passF N (fun FbN=>lin3e395_band.initial_width (S N) FbN) fr0 qe /\ qeShort N<=qe<=qeShort N+8.
Proof.
 intros K9 K41 Tu P B. assert (K7:7<=level N) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9).
 unfold stopT in B. destruct (lS r);cbn in P;try discriminate P;clear P.
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.oneT in F. apply lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 F)) as Ga.
   do 2 eexists. split;[exact (lin3xs6_z_x32_one.pass_oneF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.one_ok _ _ K7 Tu B))|].
   rewrite (lin3x32_one.size_one _ K9 K41:lin3xs6_z_x32_one.qeOne _=_). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.twoT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   do 2 eexists. split;[exact (lin3xs6_z_x07_cross.pass_twoF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.two_ok _ _ K7 Tu B))|].
   rewrite (lin3x32_one.size_two _ K9 K41). split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.fourT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   do 2 eexists. split;[exact (lin3xs6_z_x07_cross.pass_fourF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.four_ok _ _ K7 Tu B))|].
   rewrite (lin3xe1_wire.size_four _ K9 K41). enough (A8:forall x,x<=S x<=x+8) by exact (A8 (lin3x07_short.qeShort N)). clear. intro. lia.
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.shortT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   destruct (lin3ya0_z_w48_c_y01g_num.short_ok _ _ K9 Tu B) as (S1 & S2).
   do 2 eexists. split;[exact (lin3xs6_z_x07_short.pass_shortF _ K41 K9 Ga S1 S2)|]. split;[apply le_n|apply Nat.le_add_r].
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01g_num.fullT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 F))) as Ga.
   do 2 eexists. split;[exact (lin3xs6_z_x28_full.pass_fullF _ K41 K9 Ga (lin3ya0_z_w48_c_y01g_num.fullb_ok _ _ K9 Tu B))|exact (lin3x31_line.qe_near _)].
 - pose proof B as F. unfold lin3ya0_z_w48_c_y01h_three.threeT in F. repeat rewrite lazy_and in F. pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
   do 2 eexists. split;[exact (lin3xs6_z_x38_three.pass_threeF _ K41 K9 Ga (lin3ya0_z_w48_c_y01h_three.three_ok _ _ K9 Tu B))|exact (lin3x31_line.qe_near _)].
Qed.
End WidthS.
