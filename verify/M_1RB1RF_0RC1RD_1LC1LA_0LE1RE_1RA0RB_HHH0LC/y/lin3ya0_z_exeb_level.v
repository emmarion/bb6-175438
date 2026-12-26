(* lin3ya0_z_exeb_level: lin3exeb_level, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e257_measured lin3e83_law lin3ex6_open lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3ex6u_fast lin3ya0_z_ex6u_fast lin3ex6u_level lin3ya0_z_ex6u_level lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_y01h_rows lin3exe_level lin3ya0_z_exe_level lin3exeb_lift lin3xs6_z_exeb_lift lin3ya0_z_exeb_lift lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_mid lin3x07_four lin3xs6_z_x07_four lin3x14_turn lin3x32_frame lin3xs6_z_x32_frame lin3x32_line lin3xs6_z_x32_line lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e257_measured.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e83_law.
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3exeb_level.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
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
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Notation liftBase := lin3ya0_z_exe_level.liftBase.
Definition bandT (k:nat) (Q:Z) : bool := lin3w48_c_y01g_num.firstT k Q &&& lin3ya0_z_w48_c_y01g_num.underT k Q (9*266864896) 1 &&& lin3ya0_z_w48_c_y01g_num.overT k Q (160*266864896) 1.
Theorem band_ok n Q : 9<=level n -> lin3ya0_z_w48_c_y01g_num.turnT (level n) Q=true -> bandT (level n) Q=true -> lin3xs6_z_x07_four.fourLift n.
Proof.
 intros K T H. assert (K7:7<=level n) by (clear - K;lia).
 unfold bandT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (lin3ya0_z_w48_c_y01g_num.band_base n Q T) as (E & Y & P).
 apply (lin3ya0_z_w48_c_y01g_num.under_ok _ _ Q E Y (9*266864896) 1 ltac:(discriminate) ltac:(discriminate)) in A.
 apply (lin3ya0_z_w48_c_y01g_num.over_ok _ _ Q E Y (160*266864896) 1 ltac:(discriminate) ltac:(discriminate)) in B.
 apply (lin3x07_four.lift_of_price n K7 (lin3ya0_z_w48_c_y01g_num.first_ok n Q K7 T F)).
 apply (lin3x14_turn.line_four_price n K7 (lin3ya0_z_w48_c_y01g_num.first_ok n Q K7 T F) P);revert A B P;generalize (lin3h92_meter.measuredL (level n) (lastTurnL (level n))) (2^lin3e83_law.pK (level n))%Z;clear;intros;lia.
Qed.
Definition liftAll (N:nat) (r:LineLevel) : bool := bandT (level N) (lQ r) &&& liftBase N r.
Section Level.
Variables (z:nat) (r:LineLevel).
Local Notation N := (S (S (S (S z)))).
Local Notation ka := (level N).
Hypothesis T : liftBase N r=true.
Local Notation m := (Z.to_nat (lM r)).
Local Notation C := (lin3x03_mid.cutDate m (lT r)).
Local Notation QL := (lastTurnL (level N)).
Local Notation D := (datesZ (S (S z)) (lCut r)).
Local Notation h2x := (Z.to_nat (idx (lU r))).
Local Notation q2 := (Z.to_nat (quo (lU r))).
Local Notation c := (indexC r).
Local Notation startN := (lin3ya0_z_exe_level.startN r).
Local Notation endN := (lin3ya0_z_exe_level.endN z r).
Local Notation all := (allRows N (S (S z)) m h2x q2 (HfOf D) (qfOf D)).
Local Notation fs := (allFronts (S (S z)) q2 c (qfOf D)).
Section Steps.
Variables src dst0 : Q*tape.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (S (S (S z))) z dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst).
Theorem core_lift s : level N=4*s+5 -> lin3xs6_z_x07_four.fourLift N -> Goal.
Proof.
 intros Ep Fo. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand). destruct (lin3ya0_z_exe_level.step_ok z r T) as (ES & ER).
 destruct ((lin3ya0_z_exe_level.ordinary_t z r T) ER) as (T0 & RD). assert (Es:startN=C) by (unfold lin3ya0_z_exe_level.startN;rewrite ER;reflexivity). assert (E1:endN=S QL) by (unfold lin3ya0_z_exe_level.endN;rewrite ES;reflexivity).
 assert (E2:endZ r=(lQ r+1)%Z) by (unfold endZ;rewrite ES;reflexivity).
 pose proof (lin3ya0_z_exe_level.size_t z r T) as Si. rewrite E2,ES in Si. pose proof (lin3w48_c_y01g_num.lifts_size_ok N (S z) startN (lQ r) (startZ r) (lin3ya0_z_exe_level.last_z z r T) (lin3ya0_z_exe_level.start_z z r T) Si) as Sf.
 pose proof (lin3ya0_z_exe_level.zero_t z r T) as Zero. pose proof (lin3ya0_z_exe_level.grow_t z r T) as Gr. rewrite E1 in Zero,Gr. rewrite Es in Sf,Gr.
 exact (lin3ya0_z_exeb_lift.line_from_lift lowa lowb (S (S z)) z s m (lT r) _ hh rc cb _ _ _ _ _ _ _ all fs 3 src dst0 (lin3exe_level.class_low z) (proj1 (proj1 (lin3ya0_z_exe_level.class_ok z r T))) (lin3ya0_z_exe_level.low3 z r T) Ep (proj1 (proj2 (proj1 (lin3ya0_z_exe_level.class_ok z r T))))
  (proj2 (lin3ya0_z_exe_level.class_ok z r T)) (lin3ya0_z_exe_level.low1 z r T) (lin3ya0_z_exe_level.low2 z r T) T0 RD (lin3ya0_z_exe_level.room_c z r T) Fo Zero Sf (lin3ya0_z_exe_level.orbit_t z r T) (lin3ya0_z_exe_level.shape_t z r T) (lin3exe_level.count_t z r) ((lin3ya0_z_exe_level.rows_t z r T) (lin3x32_line.slotFront (lT r))) (lin3ya0_z_exe_level.last_t z r T _) Gr Start Run Out Hand).
Qed.
End Steps.
End Level.
Section Tables.
Variables (N:nat) (r:LineLevel) (src dst0:Q*tape).
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (N-1) (N-4) dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst).
Theorem lift_all_level : liftAll N r=true -> Goal.
Proof.
 intro H. unfold liftAll in H. apply lazy_and in H. destruct H as (B & T).
 assert (F:5<=N) by (pose proof T as T1;unfold lin3ya0_z_exe_level.liftBase,classT in T1;repeat rewrite lazy_and in T1;apply Nat.leb_le;tauto).
 destruct (big N F) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 pose proof (proj1 (proj2 (proj1 (lin3ya0_z_exe_level.class_ok z r T)))) as K9. pose proof (proj1 (proj2 (proj2 (proj1 (lin3ya0_z_exe_level.class_ok z r T))))) as M4.
 destruct (five_of _ (proj1 K9) M4) as (s & Es).
 exact (core_lift z r T src dst0 Start Run En s Es (band_ok _ _ (proj1 K9) (lin3ya0_z_exe_level.turn_t z r T) B)).
Qed.
End Tables.
Definition liftAllF (N:nat) (r:LineLevel) : bool :=
 bandT (level N) (lQ r) &&& (stepL r &&& classT N r &&& lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (N-3) (lQ r) (endZ r) (startZ r) &&& lin3ya0_z_ex6u_level.rootsT N r &&& lin3ya0_z_ex6u_fast.tableF N r).
Theorem lift_all_eq N r : liftAllF N r=liftAll N r.
Proof. unfold liftAllF,liftAll,lin3ya0_z_exe_level.liftBase,lin3ya0_z_ex6u_fast.tableF,tableT. rewrite lin3ya0_z_ex6u_fast.rows_l. reflexivity. Qed.
End WidthS.
