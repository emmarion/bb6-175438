(* lin3xd3_level: the checker for a lifted MergeFour line level over an ordinary root at BOTH residues of the level mod 8 (level <= 166, any root cut class).
   liftAll = lin3x43_level.liftLine without its test k mod 8 = 1; it accepts all that liftLine accepts (lift_all_wider). *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e257_measured lin3e573_order lin3e9_unit lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i42_link lin3r_rules lin3v05_end lin3w48_c_y01g_num lin3w48_c_y01h_level lin3w48_linefast lin3x03_ltwo lin3x03_mid lin3x07_four lin3x07_site lin3x32_frame lin3x32_line lin3x34_cap lin3x43_lift lin3x43_level lin3xd3_lift lin3x14_turn lin3w48_pow lin3y01h_cap lin3y01h_free lin3y01h_orbit lin3y01h_rows.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e573_order.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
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
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place.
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
Local Notation liftsAt ka := (lin3x34_cap.anyLifts ka).
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
From L3 Require Import lin3y01h_cap lin3y01h_free lin3w48_c_y01h_level.
Local Notation dt := lin3y01h_rows.dt.
Local Notation dt2 := lin3y01h_rows.dt2.
Local Notation Mf := lin3y01h_rows.Mf.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Open Scope bool_scope.
Local Open Scope nat_scope.
Notation liftBase := lin3x43_level.liftBase.
Notation stepL := lin3x43_level.stepL.
(* the lift band alone: price between the edges 9 and 160, no condition on the level mod 8 (liftBase asks level mod 4 = 1) *)
Definition bandT (k:nat) (Q:Z) : bool := lin3w48_c_y01g_num.firstT k Q &&& lin3w48_c_y01g_num.underT k Q (9*266864896) 1 &&& lin3w48_c_y01g_num.overT k Q (160*266864896) 1.
Theorem band_ok n Q : 9<=level n -> lin3w48_c_y01g_num.turnT (level n) Q=true -> bandT (level n) Q=true -> lin3x07_four.fourLift n.
Proof.
 intros K T H. assert (K7:7<=level n) by (clear - K;lia).
 unfold bandT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (lin3w48_c_y01g_num.band_base n Q T) as (E & Y & P).
 apply (lin3w48_c_y01g_num.under_ok _ _ Q E Y (9*266864896) 1 ltac:(discriminate) ltac:(discriminate)) in A.
 apply (lin3w48_c_y01g_num.over_ok _ _ Q E Y (160*266864896) 1 ltac:(discriminate) ltac:(discriminate)) in B.
 apply (lin3x07_four.lift_of_price n K7 (lin3w48_c_y01g_num.first_ok n Q K7 T F)).
 apply (lin3x14_turn.line_four_price n K7 (lin3w48_c_y01g_num.first_ok n Q K7 T F) P);revert A B P;generalize (lin3h92_meter.measuredL (level n) (lastTurnL (level n))) (2^lin3e83_law.pK (level n))%Z;clear;intros;lia.
Qed.
Lemma five_of n : 9<=level n -> level n mod 4=1 -> exists s,level n=4*s+5.
Proof. intros K M. pose proof (Nat.div_mod_eq (level n) 4) as D. rewrite M in D. exists (level n/4-1). clear - D K. lia. Qed.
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
Local Notation startN := (lin3x43_level.startN r).
Local Notation endN := (lin3x43_level.endN z r).
Local Notation all := (allRows N (S (S z)) m h2x q2 (HfOf D) (qfOf D)).
Local Notation fs := (allFronts (S (S z)) q2 c (qfOf D)).
Section Steps.
Variables src dst0 : Q*tape.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Run : src -[tm]->+ dst0.
Hypothesis En : lineEntry (S (S (S z))) z dst0.
Local Notation Goal := (exists dst,src -[tm]->+ dst /\ nextAt N (S (S z)) false (Wk (S N) (S (S z))) dst).
Theorem core_lift s : level N=4*s+5 -> lin3x07_four.fourLift N -> Goal.
Proof.
 intros Ep Fo. destruct En as (lowa & lowb & hh & rc & cb & Out & Hand). destruct (lin3x43_level.step_ok z r T) as (ES & ER).
 destruct ((lin3x43_level.ordinary_t z r T) ER) as (T0 & RD). assert (Es:startN=C) by (unfold lin3x43_level.startN;rewrite ER;reflexivity). assert (E1:endN=S QL) by (unfold lin3x43_level.endN;rewrite ES;reflexivity).
 assert (E2:endZ r=(lQ r+1)%Z) by (unfold endZ;rewrite ES;reflexivity).
 pose proof (lin3x43_level.size_t z r T) as Si. rewrite E2,ES in Si. pose proof (lin3w48_c_y01g_num.lifts_size_ok N (S z) startN (lQ r) (startZ r) (lin3x43_level.last_z z r T) (lin3x43_level.start_z z r T) Si) as Sf.
 pose proof (lin3x43_level.zero_t z r T) as Zero. pose proof (lin3x43_level.grow_t z r T) as Gr. rewrite E1 in Zero,Gr. rewrite Es in Sf,Gr.
 exact (lin3xd3_lift.line_from_lift lowa lowb (S (S z)) z s m (lT r) _ hh rc cb _ _ _ _ _ _ _ all fs 3 src dst0 (lin3x43_level.class_low z) (proj1 (proj1 (lin3x43_level.class_ok z r T))) (lin3x43_level.low3 z r T) Ep (proj1 (proj2 (proj1 (lin3x43_level.class_ok z r T))))
  (proj2 (lin3x43_level.class_ok z r T)) (lin3x43_level.low1 z r T) (lin3x43_level.low2 z r T) T0 RD (lin3x43_level.room_c z r T) Fo Zero Sf (lin3x43_level.orbit_t z r T) (lin3x43_level.shape_t z r T) (lin3x43_level.count_t z r) ((lin3x43_level.rows_t z r T) (lin3x32_line.slotFront (lT r))) (lin3x43_level.last_t z r T _) Gr Start Run Out Hand).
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
 assert (F:5<=N) by (pose proof T as T1;unfold lin3x43_level.liftBase,classT in T1;repeat rewrite lazy_and in T1;apply Nat.leb_le;tauto).
 destruct (big N F) as (z & E). subst N. cbn [Nat.sub] in *. rewrite Nat.sub_0_r in En.
 pose proof (proj1 (proj2 (proj1 (lin3x43_level.class_ok z r T)))) as K9. pose proof (proj1 (proj2 (proj2 (proj1 (lin3x43_level.class_ok z r T))))) as M4.
 destruct (five_of _ (proj1 K9) M4) as (s & Es).
 exact (core_lift z r T src dst0 Start Run En s Es (band_ok _ _ (proj1 K9) (lin3x43_level.turn_t z r T) B)).
Qed.
Theorem lift_all_wider : lin3x43_level.liftLine N r=true -> liftAll N r=true.
Proof.
 unfold lin3x43_level.liftLine,liftAll,bandT,stopT. intro H. apply lazy_and in H. destruct H as (B & T). apply lazy_and. split;[|exact T].
 assert (E:lS r=MergeLift).
 { unfold lin3x43_level.liftBase in T. repeat rewrite lazy_and in T. destruct T as ((((A & _) & _) & _) & _). unfold lin3x43_level.stepL in A. destruct (lS r);try discriminate A. reflexivity. }
 rewrite E in B. unfold lin3w48_c_y01g_num.liftT in B. repeat rewrite lazy_and in B. repeat rewrite lazy_and. tauto.
Qed.
End Tables.
Definition liftAllF (N:nat) (r:LineLevel) : bool :=
 bandT (level N) (lQ r) &&& (stepL r &&& classT N r &&& lin3w48_c_y01g_num.sizeT (slotE (lS r)) N (N-3) (lQ r) (endZ r) (startZ r) &&& rootsT N r &&& lin3w48_linefast.tableF N r).
Theorem lift_all_eq N r : liftAllF N r=liftAll N r.
Proof. unfold liftAllF,liftAll,lin3x43_level.liftBase,lin3w48_linefast.tableF,tableT. rewrite lin3w48_linefast.rows_l. reflexivity. Qed.
