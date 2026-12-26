(* lin3xs6_z_w10_line: lin3w10_line WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w10_line. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e584_row lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i42_low lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3v13_link lin3xs6_z_v13_link lin3v20_lfour lin3w03_size lin3xs6_z_w03_size lin3w10_size lin3xs6_z_w10_size lin3x07_lend lin3xs6_z_x07_lend lin3x07_step lin3xs6_z_x07_step.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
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
From L3 Require Import lin3e223_place lin3e35_kap.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3w10_line.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn rearAfter lin3e716_seed.rootSeed.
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
Section Line.
Variables (n z CR:nat) (v0:lin3e257_budget.fields) (ws:list lin3f27_fold.rowD).
Hypothesis K : level n=z+7.
Local Notation k := (level n).
Local Notation up := (upperP (level n)).
Local Notation T := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation F := (4^(5+z)).
Local Notation u := (lin3h94_tail.turnsLeftO true (S n) (lin3v20_lfour.fourH n)).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation qe := (lin3v20_lfour.qeFour n).
Local Notation d0 := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Definition sizesFour : Prop :=
 F<=u /\ u<=2*F /\ QL<=8*F /\ 2*F+1<=u+4*(S QL-CR) /\ S QL-CR<=P0K k /\ CR<S QL.
Definition rootGuardFour : Prop :=
 lin3xs6_z_v13_link.rowGuardV 9 d0 r0 CR (lin3e259_index.markerAt 2 CR) (S QL) v0 (lin3f27_link.F1,3) (qe-(2*(3+z)+1)+2*(3+z)+1) qe /\
 0<lin3e716_iter.savedCount d0 r0 CR (lin3e259_index.markerAt 2 CR) (S QL-CR).
Hypothesis N : sizesFour.
Hypothesis G : rowsGrow ws+rowGrow d0 r0 CR (S QL)<=8*T.
Lemma floor_line : Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe. Proof. exact (lin3xs6_z_w10_size.four_floor n z K (proj1 N)). Qed.
Lemma high_line : qe+(rowsGrow ws+rowGrow d0 r0 CR (S QL))<=16*T /\ qe+(rowsGrow ws+rowGrow d0 r0 CR (S QL))+16<=limit up.
Proof. destruct N as (_ & A & B & _). exact (lin3w10_size.four_high n z K _ A B G). Qed.
Theorem root_window : Pnx (dP d0)+39<=qe-(2*(3+z)+1)+2*(3+z)+1 /\ qe+rowGrow d0 r0 CR (S QL)+3<=limit (dP d0).
Proof.
 change (dP d0) with up. pose proof floor_line as A. pose proof (proj2 high_line) as B. pose proof (lin3w03_size.root_floor k z) as C.
 revert A B C. generalize T qe (Pnx up) (limit up) (rowsGrow ws) (rowGrow d0 r0 CR (S QL)). clear. intros. lia.
Qed.
End Line.
