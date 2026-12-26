From L3 Require lin3e223_place lin3e437_six lin3e554_source lin3e653_start lin3e668_law lin3e671_law lin3e716_iter lin3e720_land lin3e720_second lin3e729_caller lin3e729_slots lin3e730_pass lin3e766_roll lin3e786_fields lin3e786_switch lin3f27_fold lin3f27_link lin3i08_join.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e653_start.
Import ListNotations.
From Coq Require Import String.
From L3 Require Import lin3e786_fields lin3e671_law lin3e720_second lin3e730_pass lin3e786_switch.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e787_stop.chooseStop lin3e699_pin.measured lin3e696_law.rootCase lin3e716_rise.rootRear.
From L3 Require Import lin3e223_place.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3f01_site.tailSite lin3e787_stop.chooseStop lin3e699_pin.measured lin3e696_law.rootCase lin3e716_rise.rootRear.
Local Transparent lin3e786_switch.secondOut.
Lemma second_row k C U :
 let d:=lin3e437_six.secondD k in let r:=lin3e554_source.initialUpper k in let x:=lin3e653_start.horizonX k in
 let m:=lin3e668_law.finalCall C in
 lin3e786_switch.secondToll k=true -> x<=m ->
 lin3e786_switch.secondOut k C U=
 lin3f27_link.rowRuns d r x (S m) (lin3e729_caller.returnFields d r x) U.
Proof.
 intros d r x m Toll L. unfold lin3e786_switch.secondOut. rewrite Toll.
 unfold lin3e720_second.secondTail,lin3e730_pass.rowBase,lin3e729_slots.oldSlots,lin3f27_link.rowRuns,
   lin3e766_roll.afterPasses. cbv zeta. fold d r x m.
 replace (S m-x) with (S (m-x)) by lia. cbn [lin3e716_iter.savedCount].
 replace (x+(m-x)) with m by lia. reflexivity.
Qed.
Lemma bottom_rows k ws T U :
 let C:=lin3e671_law.rootDate k in
 let d:=lin3e437_six.secondD k in let r:=lin3e554_source.initialUpper k in let x:=lin3e653_start.horizonX k in
 let m:=lin3e668_law.finalCall C in
 lin3e786_switch.secondToll k=true -> x<=m -> U=lin3f27_fold.rowsRuns ws T ->
 lin3e786_fields.rootBottom k U=
 lin3e729_slots.slotRuns (upperP k) (lin3e720_land.slots k C)
  (lin3f27_fold.rowsRuns ((d,r,x,S m,lin3e729_caller.returnFields d r x)::ws) T).
Proof.
 intros C d r x m Toll L ->. rewrite lin3i08_join.bottom_slots. fold C.
 rewrite (second_row k C _ Toll L). reflexivity.
Qed.
