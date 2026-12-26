(* lin3ya0_z_xg2_wide: lin3xg2_wide, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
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
From L3 Require lin3xe1_wire lin3xe5_root lin3ya0_z_xe5_root lin3xe5_num lin3ya0_z_xe5_num lin3xe5_level lin3ya0_z_xe5_level lin3xf2_orbit lin3xf2_pass lin3ya0_z_xf2_pass lin3xf2_lean lin3xf2_four lin3ya0_z_xf2_four lin3xf2_lift lin3ya0_z_xf2_lift lin3xf2_empty lin3ya0_z_xf2_empty.
From L3 Require Import lin3xf2_free lin3xs6_z_xf2_free lin3xf2_num lin3ya0_z_xf2_num.
From L3 Require lin3e41_tow lin3h17_e546_gate lin3v20_mid lin3w03_size lin3xs6_z_w03_size lin3e584_row lin3x11_step lin3xs6_z_x11_step lin3xg2_sweep lin3ya0_z_xg2_sweep lin3xg2_kind lin3xs6_z_xg2_kind.
From L3 Require Import lin3e20_zone lin3xg2_level lin3ya0_z_xg2_level.
From L3 Require lin3h92_meter lin3xg4_sweep lin3xs6_z_xg4_sweep lin3xg4_num lin3ya0_z_xg4_num lin3xg4_level lin3ya0_z_xg4_level.
From L3 Require Import lin3xg2_branch lin3xs6_z_xg2_branch lin3ya0_z_xg2_branch lin3xg2_dates lin3ya0_z_xg2_dates.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xg2_wide.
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
Local Notation F1 := lin3f27_link.F1.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition mergeB (N:nat) (r:LineLevel) : bool := lin3xg4_level.passStop (lS r) &&& stopT N r &&& lin3w48_c_y01g_num.sizeT 0 N (N-3) (lQ r) (lQ r) (cutZ r+1) &&&
 lin3ya0_z_w48_c_y01g_num.turnT (level N) (lQ r) &&& lin3w48_c_y01g_num.roomT (level N) (cutZ r+1) (lQ r) &&& lin3ya0_z_w48_c_y01g_num.zeroT0 (level N) (lQ r) &&& lin3ya0_z_xg4_num.mergeT (level N) (2*lM r+6).
Theorem merge_sound : branchSound mergeSel (fun r=>r) mergeB.
Proof.
 intros N r m K9 K41 Big V Se H. unfold mergeB in H. repeat rewrite lazy_and in H. destruct H as ((((((P & St) & Si) & Tu) & Ro) & Ze) & Me).
 destruct (sel_t r Se) as (_ & T1). destruct (ends_t r Se P) as (ES & EE). assert (K7:7<=level N) by (clear - K9;lia).
 pose proof (proj2 (lin3ya0_z_w48_c_y01g_num.turn_ok _ _ Tu)) as EQ. assert (EC:Z.of_nat (4*m+14)=(cutZ r+1)%Z) by (unfold cutZ;rewrite T1;clear - V;lia).
 destruct (lin3w48_c_y01g_num.room_ok N (4*m+14) _ (lQ r) K9 K41 EC EQ Ro) as (Late & Room).
 pose proof (lin3ya0_z_xg4_num.mergeRoot_ok N m (2*lM r+6) K7 ltac:(clear - V;lia) Me Late) as Rt. pose proof (lin3ya0_z_w48_c_y01g_num.zero_ok _ _ _ K7 EQ Ze) as Zero.
 destruct (lin3ya0_z_xg4_level.stop_pass N r K9 K41 Tu P St) as (fr0 & qe & Pa & Near).
 exists (4*m+14),(lin3h92_meter.lastTurnL (level N)). rewrite ES,EE.
 split;[clear - Late;lia|]. split;[exact EC|]. split;[exact EQ|]. split;[intros Q H;apply (proj1 Rt);clear - H;lia|]. split;[intros Q H;apply Room;clear - H;lia|].
 intros lt qs ws all fs Sh Len Gr Fr La.
 assert (K1:level N=N-3+7) by (clear - K9;unfold level in *;lia).
 pose proof (lin3w48_c_y01g_num.full_ok N (N-3) (4*m+14) (lQ r) _ EQ EC Si) as Sf.
 exact (lin3xs6_z_xg4_sweep.merge_sweep N m (N-3) fr0 qe _ K7 ltac:(clear - Big;lia) Rt (fun Q H=>Room Q (Nat.lt_trans _ _ _ H (ltac:(clear;lia):4*m+13<4*m+14))) Pa Zero ltac:(clear - Big K9;lia)
  (lin3xs6_z_xg4_sweep.miss_rows_any N m (N-3) qe all _ fs 3 K1 Sf Gr Near Sh Len (Fr F1) (La _))).
Qed.
Definition lineWide : nat -> LineLevel -> bool := extG mergeSel (fun r=>r) mergeB (onRow rowsD) lineDates.
Definition lineWideF : nat -> LineLevel -> bool := extG mergeSel (fun r=>r) mergeB (onRow rowsDF) lineDatesF.
Theorem lineWide_level : levelSound lineWide.
Proof. exact (ext_level _ _ _ _ _ merge_sound tableD_sound lineDates_level). Qed.
Theorem lineWide_eq N r : lineWideF N r=lineWide N r.
Proof. unfold lineWideF,lineWide,extG,onRow,rowsDF,rowsD. rewrite nums_eqD,lineDates_eq. reflexivity. Qed.
End WidthS.
