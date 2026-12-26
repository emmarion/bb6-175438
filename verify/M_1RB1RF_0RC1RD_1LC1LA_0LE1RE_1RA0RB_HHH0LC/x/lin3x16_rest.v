From L3 Require lin3v19_hstep lin3v22_step lin3v23_chain lin3v23_low lin3v23_rows.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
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
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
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
Local Notation lowaS := lin3v23_rows.lowaS.
Local Notation lowbS := lin3v23_rows.lowbS.
Theorem out_std n z hh rc cb res dst : lin3v19_hstep.childOutH n z hh rc cb res dst -> lin3v23_chain.childOutR lowaS lowbS n z hh rc cb res dst.
Proof.
 unfold lin3v23_chain.childOutR,lin3v23_chain.childSizeR,lin3v23_chain.endSizeR. rewrite lin3v23_rows.low10_std. exact (fun H=>H).
Qed.
Theorem hand_std n z hh rc cb : lin3v22_step.handOK n z hh rc cb -> lin3v23_low.handOKR lowaS lowbS n z hh rc cb.
Proof.
 unfold lin3v23_low.handOKR,lin3v23_chain.childSizeR,lin3v23_chain.endSizeR. rewrite lin3v23_rows.low10_std. exact (fun H=>H).
Qed.
