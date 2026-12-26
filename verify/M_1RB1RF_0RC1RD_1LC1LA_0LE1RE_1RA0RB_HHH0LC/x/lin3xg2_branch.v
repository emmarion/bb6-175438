(* lin3xg2_branch: a root / stop branch as ONE fact (sweepsFrom), and how a checker is extended by such a branch (ext_level) *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e395_band lin3e573_order lin3e9_unit lin3ex6_open lin3ex6u_base lin3ex6u_fast lin3ex6u_s_four lin3ex6u_s_lean lin3ex6u_s_lift lin3ex6u_s_pass lin3ex6u_y01h_free lin3ex6u_y01h_orbit lin3ex6u_y01h_rows lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3r_rules lin3v05_end lin3v20_lfour lin3w10_line lin3w48_c_y01g_num lin3w48_c_y01h_three lin3x03_ltwo lin3x03_mid lin3x07_cross lin3x07_four lin3x07_short lin3x07_site lin3x08_ready lin3x10_leanroot lin3x28_full lin3x31_empty lin3x31_line lin3x32_frame lin3x32_line lin3x32_one lin3x38_three lin3x91_num lin3y01h_cap.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e573_order.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
Local Opaque lin3e671_law.rootDate.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
Local Opaque upperP.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place.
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
From L3 Require Import lin3y01h_cap lin3ex6u_y01h_free.
Local Notation lineEntry := lin3x32_frame.lineEntry.
From L3 Require Import lin3ex6u_base.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
From L3 Require lin3xe1_wire lin3xe5_root lin3xe5_num lin3xe5_level lin3xf2_orbit lin3xf2_pass lin3xf2_lean lin3xf2_four lin3xf2_lift lin3xf2_empty.
From L3 Require Import lin3xf2_free lin3xf2_num.
From L3 Require lin3e41_tow lin3h17_e546_gate lin3v20_mid lin3w03_size lin3e584_row lin3x11_step lin3xg2_sweep lin3xg2_kind.
From L3 Require Import lin3e20_zone lin3xg2_level.
(* INTERFACE, root and stop side, one branch: from the rows (their list, growth, guards, last front) the root and the stop run the last sweep.
   CR = the date after the root's last visit, QE = the last turn.  Which root it is and how the stop ends are not visible above this line. *)
Definition sweepsFrom (N m z CR QE:nat) : Prop := forall lt qs ws all fs,
 (forall wz,lin3v20_mid.midRows lt qs ws wz -> wz=all) -> length all=3+z ->
 rowsGrow all+rowGrow (d0 N) (r0 N) CR (S QE)<=8*lin3e41_tow.dP (lin3e584_row.profile (level N) (S z)) ->
 (forall f0,lin3w03_size.rowsAll2 10 (Pnx (upperP (level N))) (f0,3) all fs) -> (forall f0,List.last fs f0=(F1,3)) ->
 lin3x11_step.sweepOK N m z (lin3v20_mid.midRows lt qs ws).
(* what a checker of line levels promises (index N = level - 4) *)
Definition levelSound (chk:nat->LineLevel->bool) : Prop := forall N r (src dst0:Q*tape),
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lineEntry (N-1) (N-4) dst0 -> chk N r=true -> exists dst,src -[tm]->+ dst /\ nextAt N (N-2) false (Wk (S N) (N-2)) dst.
(* the test bt of one root / stop branch; view = the record the rows' table reads (its lM, start date and end date), so a new stop or root may borrow an old name there *)
Definition branchSound (sel:LineLevel->bool) (view:LineLevel->LineLevel) (bt:nat->LineLevel->bool) : Prop := forall N r m,
 9<=level N -> level N mod 4=1 -> 1000+4*level N<=m -> Z.of_nat m=lM (view r) -> sel r=true -> bt N r=true ->
 exists CR QE,CR<S QE /\ Z.of_nat CR=startZ (view r) /\ Z.of_nat QE=endZ (view r) /\ (forall Q,Q<=4*m+11 -> @lin3h17_e546_gate.rootLimit true (level N) Q) /\
  (forall Q,Q<=4*m+11 -> lin3h05_origin.roomAtO true N Q) /\ sweepsFrom N m (N-3) CR QE.
Lemma class_all N r : classT N r=true -> exists z,N=S (S (S (S z))) /\ 1<=z /\ 9<=level N /\ level N mod 4=1 /\ 1000+4*level N<=Z.to_nat (lM r) /\ Z.of_nat (Z.to_nat (lM r))=lM r /\
 liftsAt (level N) /\ (Z.of_nat (level N)<=1072000000)%Z.
Proof.
 unfold classT. rewrite !lazy_and. intros ((((A & O) & B) & E) & F). apply Nat.leb_le in A. apply Z.leb_le in B. apply Nat.eqb_eq in E. apply Z.leb_le in F.
 pose proof (Z2Nat.id (lM r) ltac:(clear - F;lia)) as V. exists (N-4). split;[clear - A;lia|]. split;[clear - A;lia|]. split;[unfold level;clear - A;lia|].
 split;[exact E|]. split;[clear - V F;lia|]. split;[exact V|]. split;[exact (lin3ex6_open.ready_of _ O)|exact B].
Qed.
(* a checker extended by a branch: records picked by sel go to the branch, all others to the old checker *)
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
 refine (lin3xg2_sweep.pair_step_lowS lowa lowb (S (S z)) z hh rc cb _ 80 lc lt qs hc P g ws src dst0 ltac:(unfold level;clear;lia) K4 Z1 ltac:(unfold level in Cap;clear - Cap;lia)
  Hand (conj K9 (le_n _)) I I Lf Orb _ Start Run Out).
 exact (Sw lt qs ws all fs Sh Len Gr Fr La).
Qed.
Theorem ext_keep sel view bt tab old bt' tab' old' : (forall N r,sel r=true -> bt N r=true -> bt' N r=true) -> (forall N r,tab N r=true -> tab' N r=true) -> (forall N r,old N r=true -> old' N r=true) ->
 forall N r,extG sel view bt tab old N r=true -> extG sel view bt' tab' old' N r=true.
Proof.
 intros A B O N r. unfold extG. destruct (sel r) eqn:Se;[|exact (O N r)]. rewrite !lazy_and. intros ((X & Y) & W). exact (conj (conj X (A N r Se Y)) (B N _ W)).
Qed.
