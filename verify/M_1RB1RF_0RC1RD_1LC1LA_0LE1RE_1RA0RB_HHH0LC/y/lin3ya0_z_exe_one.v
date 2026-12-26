(* lin3ya0_z_exe_one: lin3exe_one, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e257_measured lin3ex6_open lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base lin3ex6u_fast lin3ya0_z_ex6u_fast lin3ex6u_level lin3ya0_z_ex6u_level lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x32_frame lin3xs6_z_x32_frame lin3x32_one lin3xs6_z_x32_one lin3x75_band lin3x75_one lin3xs6_z_x75_one lin3y01g_cap.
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
From L3 Require Import lin3y01g_cap lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3exe_one.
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
Lemma base_eq N r : lin3ya0_z_ex6u_level.baseF N r=lin3ya0_z_ex6u_level.baseT N r.
Proof. unfold lin3ya0_z_ex6u_level.baseF,lin3ya0_z_ex6u_level.baseT,lin3ya0_z_ex6u_fast.tableF,tableT. rewrite lin3ya0_z_ex6u_fast.rows_l. reflexivity. Qed.
Definition oneWideT (k:nat) (Q:Z) : bool := (lin3w48_c_y01g_num.firstT k Q &&& Nat.eqb (k mod 8) 1 &&& lin3ya0_z_w48_c_y01g_num.overT k Q 5 1)%bool.
Definition lineOneT (N:nat) (r:LineLevel) : bool :=
 ((match lS r with CrossOne => oneWideT (level N) (lQ r) | _ => false end) &&& lin3ya0_z_ex6u_level.baseF N r)%bool.
Theorem line_level_one (N:nat) (r:LineLevel) (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry (N-1) (N-4) dst0 -> lineOneT N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. unfold lineOneT in H. apply lazy_and in H. destruct H as (B & T). rewrite base_eq in T.
 destruct (lin3ya0_z_ex6u_level.facts_n N r T) as (Tu & K9 & K41).
 assert (K7:7<=level N) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9).
 destruct (lS r) eqn:ES;try discriminate B.
 unfold oneWideT in B. repeat rewrite lazy_and in B. destruct B as ((F & M) & A). apply Nat.eqb_eq in M.
 pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu F) as Ga.
 destruct (lin3ya0_z_w48_c_y01g_num.band_base _ _ Tu) as (E & Y & _).
 apply (lin3ya0_z_w48_c_y01g_num.over_ok _ _ _ E Y 5 1 ltac:(discriminate) ltac:(discriminate)) in A. rewrite Z.mul_1_l in A.
 assert (Od:exists s,level N=4*s+5 /\ Nat.even s=false).
 { pose proof (Nat.div_mod_eq (level N) 8) as D. rewrite M in D. exists (2*(level N/8-1)+1). split;[clear - D K9;lia|].
   rewrite <-Nat.negb_odd. replace (Nat.odd (2*(level N/8-1)+1)) with true;[reflexivity|]. symmetry. apply Nat.odd_spec. exists (level N/8-1). reflexivity. }
 destruct Od as (s & Es & Ev).
 refine (lin3ya0_z_ex6u_level.line_pass N r src dst0 Start Run En _ _ T ltac:(rewrite ES;discriminate) ltac:(rewrite ES;discriminate)
   (lin3xs6_z_x75_one.pass_oneF_odd N K41 K9 Ga (lin3x75_band.line_one_refused N K7 Ga A) (lin3x75_one.turns_odd N s Es K9 Ev)) _).
 rewrite (lin3x32_one.size_one _ K9 K41:lin3xs6_z_x32_one.qeOne _=_). split;[apply le_n|apply Nat.le_add_r].
Qed.
End WidthS.
