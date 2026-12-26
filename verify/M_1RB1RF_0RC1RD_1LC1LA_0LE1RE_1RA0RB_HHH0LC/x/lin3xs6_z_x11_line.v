(* lin3xs6_z_x11_line: lin3x11_line WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x11_line. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e368_origin lin3e41_tow lin3e584_row lin3e714_train lin3xs6_z_e714_train lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i42_low lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3v05_band lin3w03_size lin3xs6_z_w03_size lin3w10_size lin3xs6_z_w10_size lin3x07_short lin3xs6_z_x07_short lin3x11_sweep lin3xs6_z_x11_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay.
From L3 Require Import lin3e223_place lin3e368_origin lin3e35_kap.
From L3 Require Import lin3x11_line.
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
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation qeShort := lin3xs6_z_x07_short.qeShort.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation shortTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n)))))).
Lemma floor_arith p f v t zz b : t+3<=f*b -> f<=v -> zz+7<=p -> 100<=p -> Z.to_nat (13+Z.of_nat zz-536870912)+(t+39+(2*(3+zz)+1))<=6*p+22+v*b+0.
Proof. intros A B C D. pose proof (Nat.mul_le_mono_r _ _ b B). lia. Qed.
