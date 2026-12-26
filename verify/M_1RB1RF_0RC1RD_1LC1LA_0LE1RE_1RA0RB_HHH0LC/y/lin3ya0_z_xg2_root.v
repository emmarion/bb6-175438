(* lin3ya0_z_xg2_root: lin3xg2_root, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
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
From L3 Require Import lin3e223_place.
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free.
From L3 Require Import lin3ex6u_base lin3xs6_z_ex6u_base lin3ya0_z_ex6u_base.
From L3 Require lin3xe1_wire lin3xg2_kind lin3xs6_z_xg2_kind lin3xg2_pass lin3ya0_z_xg2_pass lin3xg2_lean lin3ya0_z_xg2_lean lin3xg2_four lin3ya0_z_xg2_four lin3xg2_lift lin3ya0_z_xg2_lift lin3xg2_empty lin3ya0_z_xg2_empty.
From L3 Require lin3ex6u_level lin3ya0_z_ex6u_level lin3xe5_root lin3ya0_z_xe5_root lin3xe5_level lin3ya0_z_xe5_level.
From L3 Require Import lin3xg2_level lin3ya0_z_xg2_level.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xg2_root.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Opaque lin3e671_law.rootDate.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
Local Opaque upperP.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Theorem root32_sound : rootSound lin3ya0_z_xe5_level.rootT32.
Proof.
 intros N r m K V L H. unfold rootFact,lin3ya0_z_xe5_level.rootT32,startAt in *. destruct (lR r).
 - destruct (lin3ya0_z_x91_num.root_ok (level N) m (lM r) (lT r) K V H) as (T0 & (L1 & L2) & L3).
 split;[exact T0|exact (conj L1 (conj L2 (conj L3 L)))].
 - destruct (lT r) as [|x];[|discriminate H]. split;[reflexivity|].
 apply lazy_and in H. destruct H as (Se & H).
 destruct (lin3ya0_z_w48_c_y01g_num.lean_ok (level N) (2*m+5) (2*lM r+5)%Z K ltac:(pose proof V as W;clear - W;lia) Se ltac:(clear;lia) H) as (Li & Ov & Le & Ba).
 assert (E0:2*S (2*m+5)=4*m+12) by (clear;lia). rewrite E0 in Li,Ov,Le,Ba. unfold lin3x03_mid.cutDate in L.
 split;[|exact Ba]. split;[exact Li|]. split;[exact Ov|]. split;[exact Le|]. clear - L. lia.
 - destruct (lT r) as [|[|[|x]]];try discriminate H;apply lazy_and in H;destruct H as (Se & H).
   + split;[left;reflexivity|].
   destruct (lin3ya0_z_xe5_root.empty_ok32 (level N) (2*m+5) (2*lM r+5)%Z K ltac:(pose proof V as W;clear - W;lia) Se ltac:(clear;lia) H) as (Li & Ov & Le). rewrite even0 in Li,Ov,Le.
   exact (conj Li (conj Ov (conj Le L))).
   + split;[right;reflexivity|].
   destruct (lin3ya0_z_xe5_root.empty_ok32 (level N) (2*m+6) (2*lM r+6)%Z K ltac:(pose proof V as W;clear - W;lia) Se ltac:(clear;lia) H) as (Li & Ov & Le). rewrite even2 in Li,Ov,Le.
   exact (conj Li (conj Ov (conj Le L))).
Qed.
End WidthS.
