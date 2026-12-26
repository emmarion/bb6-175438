(* lin3xs6_z_xg2_branch: lin3xg2_branch WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xg2_branch. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e395_band lin3e573_order lin3e9_unit lin3ex6_open lin3ex6u_base lin3xs6_z_ex6u_base lin3ex6u_fast lin3ex6u_s_four lin3xs6_z_ex6u_s_four lin3ex6u_s_lean lin3xs6_z_ex6u_s_lean lin3ex6u_s_lift lin3xs6_z_ex6u_s_lift lin3ex6u_s_pass lin3xs6_z_ex6u_s_pass lin3ex6u_y01h_free lin3xs6_z_ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3xs6_z_i42_link lin3r_rules lin3v05_end lin3v20_lfour lin3w10_line lin3xs6_z_w10_line lin3w48_c_y01g_num lin3w48_c_y01h_three lin3x03_ltwo lin3xs6_z_x03_ltwo lin3x03_mid lin3x07_cross lin3xs6_z_x07_cross lin3x07_four lin3xs6_z_x07_four lin3x07_short lin3xs6_z_x07_short lin3x07_site lin3xs6_z_x07_site lin3x08_ready lin3xs6_z_x08_ready lin3x10_leanroot lin3x28_full lin3xs6_z_x28_full lin3x31_empty lin3x31_line lin3xs6_z_x31_line lin3x32_frame lin3xs6_z_x32_frame lin3x32_line lin3xs6_z_x32_line lin3x32_one lin3xs6_z_x32_one lin3x38_three lin3xs6_z_x38_three lin3x91_num lin3y01h_cap.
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
From L3 Require Import lin3ex6u_base lin3xs6_z_ex6u_base.
From L3 Require lin3xe1_wire lin3xe5_root lin3xe5_num lin3xe5_level lin3xs6_z_xe5_level lin3xf2_orbit lin3xf2_pass lin3xs6_z_xf2_pass lin3xf2_lean lin3xf2_four lin3xs6_z_xf2_four lin3xf2_lift lin3xs6_z_xf2_lift lin3xf2_empty lin3xs6_z_xf2_empty.
From L3 Require Import lin3xf2_free lin3xs6_z_xf2_free lin3xf2_num.
From L3 Require lin3e41_tow lin3h17_e546_gate lin3v20_mid lin3w03_size lin3xs6_z_w03_size lin3e584_row lin3x11_step lin3xs6_z_x11_step lin3xg2_sweep lin3xs6_z_xg2_sweep lin3xg2_kind lin3xs6_z_xg2_kind.
From L3 Require Import lin3e20_zone lin3xg2_level lin3xs6_z_xg2_level.
From L3 Require Import lin3xg2_branch.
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
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation liftsAt ka := (lin3ex6_open.openReady ka).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation F1 := lin3f27_link.F1.
Local Notation lineEntry := lin3xs6_z_x32_frame.lineEntry.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Definition sweepsFrom (N m z CR QE:nat) : Prop := forall lt qs ws all fs,
 (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+z ->
 rowsGrow all+rowGrow (d0 N) (r0 N) CR (S QE)<=8*lin3e41_tow.dP (lin3e584_row.profile (level N) (S z)) ->
 (forall f0,lin3xs6_z_w03_size.rowsAll2 10 (Pnx (upperP (level N))) (f0,3) all fs) -> (forall f0,List.last fs f0=(F1,3)) ->
 lin3xs6_z_x11_step.sweepOK N m z (lin3v20_mid.midRows lt qs ws).
Definition levelSound (chk:nat->LineLevel->bool) : Prop := forall N r (src dst0:Q*tape),
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> chk N r=true -> exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
Definition branchSound (sel:LineLevel->bool) (view:LineLevel->LineLevel) (bt:nat->LineLevel->bool) : Prop := forall N r m,
 9<=level N -> level N mod 4=1 -> 1000+4*level N<=m -> Z.of_nat m=lM (view r) -> sel r=true -> bt N r=true ->
 exists CR QE,CR<S QE /\ Z.of_nat CR=startZ (view r) /\ Z.of_nat QE=endZ (view r) /\ (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level N) Q) /\
  (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q) /\ sweepsFrom N m (N-3) CR QE.
Lemma class_all N r : classT N r=true -> exists z,N=S (S (S (S z))) /\ 1<=z /\ 9<=level N /\ level N mod 4=1 /\ 1000+4*level N<=Z.to_nat (lM r) /\ Z.of_nat (Z.to_nat (lM r))=lM r /\
 liftsAt (level N) /\ (Z.of_nat (level N)<=Z.of_nat (level N))%Z.
Proof.
 unfold classT. rewrite !lazy_and. intros ((((A & O) & B) & E) & F). apply Nat.leb_le in A. apply Z.leb_le in B. apply Nat.eqb_eq in E. apply Z.leb_le in F.
 pose proof (Z2Nat.id (lM r) ltac:(clear - F;lia)) as V. exists (N-4). split;[clear - A;lia|]. split;[clear - A;lia|]. split;[unfold level;clear - A;lia|].
 split;[exact E|]. split;[clear - V F;lia|]. split;[exact V|]. split;[exact (lin3ex6_open.ready_of _ O)|exact B].
Qed.
Definition extG (sel:LineLevel->bool) (view:LineLevel->LineLevel) (bt tab old:nat->LineLevel->bool) (N:nat) (r:LineLevel) : bool :=
 if sel r then classT N (view r) &&& bt N r &&& tab N (view r) else old N r.
Theorem ext_level sel view bt tab old : branchSound sel view bt -> tableSound tab -> levelSound old -> levelSound (extG sel view bt tab old).
Proof.
 intros Br Tab Old N r src dst0 Start Run En H. unfold extG in H. destruct (sel r) eqn:Se;[|exact (Old N r src dst0 Start Run En H)].
 repeat rewrite lazy_and in H. destruct H as ((Cl & B) & T). destruct (class_all N _ Cl) as (z & EN & Z1 & K9 & K41 & Big & V & Lf & Cap).
 destruct (Br N r _ K9 K41 Big V Se B) as (CR & QE & Late & EC & EQ & Lim & Room & Sw).
 destruct (Tab N _ _ CR QE (conj K9 (le_n _)) V Lf Lim Room Cap Late EC EQ T) as (lc & lt & qs & hc & P & g & ws & all & fs & Orb & Sh & Len & Gr & Fr & La).
 clear B T Cl Br Tab Old. subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand).
 assert (K4:level (S (S (S z))) mod 4=0).
 { change (level (S (S (S (S z))))) with (S (level (S (S (S z))))) in K41. revert K41. generalize (level (S (S (S z)))). clear. intros k H.
   pose proof (Nat.div_mod_eq (S k) 4) as E. rewrite H in E. replace k with (S k/4*4) by (clear - E;lia). apply Nat.Div0.mod_mul. }
 refine (lin3xs6_z_xg2_sweep.pair_step_lowS lowa lowb (S (S z)) z hh rc cb _ 80 lc lt qs hc P g ws src dst0 ltac:(unfold level;clear;lia) K4 Z1 ltac:(unfold level in Cap;clear - Cap;lia)
  Hand (conj K9 (le_n _)) I I Lf Orb _ Start Run Out).
 exact (Sw lt qs ws all fs Sh Len Gr Fr La).
Qed.
