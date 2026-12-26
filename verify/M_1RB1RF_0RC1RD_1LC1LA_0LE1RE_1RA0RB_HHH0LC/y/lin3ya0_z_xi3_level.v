(* lin3ya0_z_xi3_level: lin3xi3_level, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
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
From L3 Require lin3xe1_wire lin3xe5_root lin3ya0_z_xe5_root lin3xe5_num lin3ya0_z_xe5_num lin3xe5_level lin3ya0_z_xe5_level lin3xf2_orbit lin3xf2_pass lin3ya0_z_xf2_pass lin3xf2_lean lin3xf2_four lin3ya0_z_xf2_four lin3xf2_lift lin3ya0_z_xf2_lift lin3xf2_empty lin3ya0_z_xf2_empty lin3xf2_level.
From L3 Require Import lin3xf2_free lin3xs6_z_xf2_free lin3xf2_num lin3ya0_z_xf2_num lin3xg3_free lin3xs6_z_xg3_free lin3xg3_num lin3ya0_z_xg3_num.
From L3 Require lin3xg3_root lin3ya0_z_xg3_root lin3xg3_lean lin3ya0_z_xg3_lean lin3xg3_orbit lin3xg3_wake lin3xs6_z_xg3_wake lin3xg3_rest lin3xg3_level lin3ya0_z_xg3_level lin3xg3_wide lin3ya0_z_xg3_wide lin3xg2_branch lin3xs6_z_xg2_branch lin3ya0_z_xg2_branch lin3xi3_rest lin3xi3_wake lin3xs6_z_xi3_wake.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xi3_level.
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
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Notation emptyFront := lin3x31_line.emptyFront.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Local Notation rootT32 := lin3ya0_z_xe5_level.rootT32.
Definition collT (k:nat) (Q:Z) : bool :=
 lin3w48_c_y01g_num.firstT k Q &&& Nat.eqb (k mod 8) 1 &&& lin3ya0_z_w48_c_y01g_num.underT k Q (24000*266864896) 4450 &&& lin3ya0_z_w48_c_y01g_num.overT k Q (24000*266864896) 4212.
Theorem coll_ok n Q : 9<=level n -> lin3ya0_z_w48_c_y01g_num.turnT (level n) Q=true -> collT (level n) Q=true ->
 lin3xs6_z_xg3_wake.switchCell n /\ lin3xi3_rest.roomLine n /\ Nat.even (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n))))))))=false.
Proof.
 intros K T H. unfold collT in H. repeat rewrite lazy_and in H. destruct H as (((F & M) & A) & B). destruct (lin3ya0_z_w48_c_y01g_num.band_base n Q T) as (E & Y & P). apply Nat.eqb_eq in M.
 assert (K7:7<=level n) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K).
 apply (lin3ya0_z_w48_c_y01g_num.under_ok _ _ Q E Y (24000*266864896) 4450 ltac:(discriminate) ltac:(discriminate)) in A. apply (lin3ya0_z_w48_c_y01g_num.over_ok _ _ Q E Y (24000*266864896) 4212 ltac:(discriminate) ltac:(discriminate)) in B.
 rewrite <-Z.mul_assoc in A,B.
 destruct (lin3xi3_rest.line_cell n K7 (lin3ya0_z_w48_c_y01g_num.first_ok n Q K7 T F) P B A) as (C1 & C2). split;[exact C1|]. split;[exact C2|].
 pose proof (Nat.div_mod_eq (level n) 8) as D. rewrite M in D.
 rewrite (lin3x07_four.turns_four_even n (2*(level n/8)-1) ltac:(clear - D K;lia) K).
 destruct (level n/8) as [|j] eqn:Ej;[exfalso;clear - D K;lia|]. replace (2*S j-1) with (S (2*j)) by (clear;lia).
 rewrite Nat.even_succ,<-Nat.negb_even,Nat.even_mul. reflexivity.
Qed.
Definition collS (N:nat) (r:LineLevel) : bool := match lS r with MergeLift => collT (level N) (lQ r) &&& lin3ya0_z_xg3_level.baseS N (lin3xe1_wire.asPass r) | _ => false end.
Theorem line_collS N r (src dst0:Q*tape) : c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> collS N r=true ->
 exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Proof.
 intros Start Run En H. unfold collS in H. destruct (lS r);try discriminate H. apply lazy_and in H. destruct H as (B & T).
 destruct (lin3ya0_z_xg3_level.facts_n N (lin3xe1_wire.asPass r) T) as (Tu & K9 & K41). cbn [lin3xe1_wire.asPass lQ] in Tu.
 assert (K7:7<=level N) by exact (Nat.le_trans _ _ _ (le_S _ _ (le_S _ _ (le_n 7))) K9).
 pose proof B as F. unfold collT in F. repeat rewrite lazy_and in F.
 pose proof (lin3ya0_z_w48_c_y01g_num.first_ok _ _ K7 Tu (proj1 (proj1 (proj1 F)))) as Ga.
 destruct (coll_ok N _ K9 Tu B) as (C1 & C2 & Ev).
 refine (lin3ya0_z_xg3_level.line_pass N (lin3xe1_wire.asPass r) src dst0 Start Run En _ _ T ltac:(discriminate) ltac:(discriminate) (lin3xs6_z_xi3_wake.pass_collF N K41 K9 Ga C1 C2 Ev) _).
 split;[apply le_S,le_n|]. clear. lia.
Qed.
Definition collSF (N:nat) (r:LineLevel) : bool := match lS r with MergeLift => collT (level N) (lQ r) &&& lin3ya0_z_xg3_level.baseSF N (lin3xe1_wire.asPass r) | _ => false end.
Theorem collS_eq N r : collSF N r=collS N r.
Proof. unfold collSF,collS. rewrite lin3ya0_z_xg3_level.base_eqS. reflexivity. Qed.
End WidthS.
