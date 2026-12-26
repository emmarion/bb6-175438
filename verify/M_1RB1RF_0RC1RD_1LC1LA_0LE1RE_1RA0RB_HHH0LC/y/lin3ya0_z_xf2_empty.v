(* lin3ya0_z_xf2_empty: lin3xf2_empty, NO LEVEL CAP.  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e395_band lin3e41_tow lin3e565_seed lin3e573_order lin3e584_row lin3e83_law lin3e9_unit lin3ex6_mid lin3ex6_open lin3ex6u_c_w09_stepr lin3ya0_z_ex6u_c_w09_stepr lin3ex6u_s_four lin3ya0_z_ex6u_s_four lin3ex6u_s_lean lin3ya0_z_ex6u_s_lean lin3ex6u_s_lift lin3ya0_z_ex6u_s_lift lin3ex6u_s_pass lin3ya0_z_ex6u_s_pass lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3v19_floor lin3v20_lfour lin3v20_mid lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3w03_size lin3xs6_z_w03_size lin3w10_line lin3xs6_z_w10_line lin3w48_c_x12_line lin3ya0_z_w48_c_x12_line lin3w48_c_x21_safe lin3ya0_z_w48_c_x21_safe lin3w48_c_y01g_fast lin3ya0_z_w48_c_y01g_fast lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3w48_c_y01h_three lin3ya0_z_w48_c_y01h_three lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_mid lin3x03_tape lin3xs6_z_x03_tape lin3x07_cross lin3xs6_z_x07_cross lin3x07_four lin3xs6_z_x07_four lin3x07_lend lin3xs6_z_x07_lend lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site lin3x08_ready lin3xs6_z_x08_ready lin3x10_leanroot lin3x12_guard lin3xs6_z_x12_guard lin3x21_open lin3x28_full lin3xs6_z_x28_full lin3x31_empty lin3x31_guard lin3xs6_z_x31_guard lin3x31_line lin3xs6_z_x31_line lin3x32_frame lin3xs6_z_x32_frame lin3x32_line lin3xs6_z_x32_line lin3x32_one lin3xs6_z_x32_one lin3x38_three lin3xs6_z_x38_three lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e83_law lin3e35_kap.
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free.
From L3 Require lin3xf2_root lin3xf2_step lin3ya0_z_xf2_step.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xf2_empty.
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
Theorem line_from_pass_empty lowa lowb n0 z m t0 wd hh rc cb lc lt qs hc P g ws all fs bb fr0 qe (src dst0:Q*tape) :
 let n:=S n0 in let k:=level n in let QL:=lastTurnL (level (S n)) in let C:=lin3x03_mid.cutDate m t0 in
 k=z+7 -> 1<=z -> (Z.of_nat z+17<=Z.of_nat z+17)%Z -> k mod 4=0 -> 9<=S k<=S k ->
 liftsAt (S k) -> S k<=16*m+43 -> 2*(8*S k+64)<=C -> t0=0 \/ t0=2 ->
 lin3x31_empty.emptyRootAt (S n) m t0 -> (forall Q,Q<C -> lin3h05_origin.roomAtO true (S n) Q) ->
 lin3xs6_z_x07_site.passF (S n) (fun FbN=>lin3e395_band.initial_width (S (S n)) FbN) fr0 qe -> qeShort (S n)<=qe<=qeShort (S n)+8 ->
 (lin3e573_order.valueAt (d0 (S n)) (r0 (S n)) QL 0<=lin3e9_unit.AP (upperP (S k)))%Z ->
 lin3xs6_z_x31_line.sizesFull (S n) (S z) (S C) ->
 lin3xf2_root.midOrbitM (S n) m wd lc lt qs hc P g ws -> (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+S z ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx (upperP (S k))) (emptyFront t0,3) all fs -> List.last fs (emptyFront t0,3)=(F1,bb) ->
 rowsGrow all+rowGrow (d0 (S n)) (r0 (S n)) (S C) (S QL)<=8*dP (lin3e584_row.profile (S k) (S (S z))) ->
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lowa lowb n z hh rc cb (lin3v19_floor.resOf n) dst0 -> lin3v23_low.handOKR lowa lowb n z hh rc cb ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n) (S (S z)) false (Wk (S (S n)) (S (S z))) dst.
Proof.
 intros n k QL C Ek Z1 Zc K4 K17 Lf HD Big T0 Em Room Pa Near Zero Sz Orb Sh Len Free Last Gr Start Run Out Hand.
 assert (K1:level (S n)=S z+7) by (change (level (S n)) with (S k);clear - Ek;lia).
 assert (K7:7<=level (S n)) by (clear - K1;lia).
 assert (K41:level (S n) mod 4=1).
 { change (level (S n)) with (S k). pose proof (Nat.div_mod_eq k 4) as E. rewrite K4,Nat.add_0_r in E. rewrite E.
   replace (S (4*(k/4))) with (1+k/4*4) by (clear;lia). rewrite Nat.Div0.mod_add. reflexivity. }
 pose proof (lin3x31_empty.empty_ready (S n) m t0 K7 T0 Em) as Rd. fold C in Rd.
 pose proof (lin3x31_empty.root_empty (S n) m t0 K7 HD T0 Em Room) as Rp. fold C in Rp.
 pose proof (lin3xs6_z_x08_ready.stop_passR (S n) (S C) (lin3x31_empty.emptyRow (S n) m t0) _ _ _ K7 Rd Pa) as St.
 assert (Sl:lin3i42_link.botOKG (dP (d0 (S n))) (FE,3) (lin3x31_empty.emptyRow (S n) m t0) /\ lin3xs6_z_x07_lend.frontV (lin3x31_empty.emptyRow (S n) m t0)=(emptyFront t0,3)).
 { destruct T0 as [E|E];rewrite E in *;[exact (lin3x31_guard.empty_slot0 (S n) m K7 Em)|exact (lin3x31_guard.empty_slot2 (S n) m K7 Em)]. }
 assert (Nf:lin3x03_tape.settle fr0<>FV) by (destruct fr0;discriminate).
 pose proof Em as (Lim & Over & Er & Late). fold C in Lim,Over,Er,Late.
 refine (lin3ya0_z_xf2_step.pair_step_lowRR lowa lowb n0 z hh rc cb m (S C) (lin3x31_empty.emptyRow (S n) m t0) wd (S QL) _ _
   lc lt qs hc P g ws src dst0 Ek K4 Z1 Zc Hand K17 I I Lf Orb Rp St _ Start Run Out).
 refine (lin3xs6_z_x31_line.line_rows_full (S n) (S z) (S C) _ _ all K1 Sz Gr Near _ _ fs (emptyFront t0,3) bb Nf Sh Len (proj2 Sl) Free Last _).
 destruct (lin3xs6_z_x31_line.root_window (S n) (S z) (S C) _ all K1 Sz Gr Near) as (Lo & Hi).
 exact (lin3xs6_z_x31_guard.empty_guard (S n) C QL _ K7 Rd Er (Nat.lt_le_incl _ _ Late) Zero Big (proj1 Sl) _ _ _ Nf Lo Hi).
Qed.
