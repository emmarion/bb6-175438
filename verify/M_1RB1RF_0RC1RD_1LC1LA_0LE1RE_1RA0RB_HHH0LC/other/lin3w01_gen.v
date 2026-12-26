From L3 Require lin3e137_cnt lin3e221_loop lin3e257_measured lin3e35_kap lin3e504_hist lin3e659_bound lin3e664_prefix lin3e669_origin lin3e671_law lin3e695_law lin3e699_guard lin3e705_end lin3e705_gate lin3e707_train lin3e768_choose lin3e786_switch lin3i45_band lin3i48_level lin3i48_shape lin3v06_coarse lin3v10_gen lin3w01_closed lin3w01_seed.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e659_bound lin3e664_prefix.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e257_measured lin3e504_hist lin3e669_origin lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e35_kap lin3e705_end.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e669_origin lin3e705_gate lin3i45_band.
Local Open Scope nat_scope.
Local Notation rowOK := lin3i48_shape.rowOK.
Lemma root_before n z : level n=z+7 -> rootDate (level n)<=lastTurn (level n).
Proof. intro K. exact (proj1 (proj2 (lin3v06_coarse.coarse_turn n z K))). Qed.
Lemma trail_count n z : level n=z+7 -> 2*(18+4*lastTurn (level n))+12<=cntA (S n) false.
Proof. intro K. exact (proj2 (proj2 (lin3v06_coarse.coarse_turn n z K))). Qed.
Lemma marker_ceiling n z : level n=z+7 ->
 wideMarker (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (S (lastTurn (level n)))<=lin3e707_train.ceiling (level n).
Proof.
 intro K. assert (K7:7<=level n) by lia.
 destruct (lin3e669_origin.bottom_ready (level n) K7) as [V _].
 pose proof (proj1 (lin3e664_prefix.usable _ _ (S (lastTurn (level n))) V)) as H.
 pose proof (Nat.Div0.mul_div_le (S (lastTurn (level n))) 2) as D.
 pose proof (lin3v06_coarse.level_system n z K) as S. cbv zeta in S. destruct S as (_ & _ & _ & _ & TH & _).
 unfold lin3e707_train.ceiling.
 assert (G:P0K (level n)<=(4*P0K (level n)+16)^2) by (rewrite Nat.pow_2_r;nia).
 revert H D TH G.
 generalize (wideMarker (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (S (lastTurn (level n)))),
  ((4*P0K (level n)+16)^2),(S (lastTurn (level n))/2),(P0K (level n)),(lastTurn (level n)).
 intros. lia.
Qed.
Theorem closedW_from n z :
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 k=z+7 -> wideFour k q -> 4<=turnsLeft m (tailPairs q) -> 0<wideMarker d r (S q) ->
 lin3e695_law.rootFirst k C -> C mod 2=0 -> lin3e786_switch.secondToll k=true ->
 lin3e768_choose.extra k=false -> rowOK (lin3i48_shape.thirdRow k) -> rowOK (lin3i48_shape.fourthRow k) ->
 (forall i,i<z -> rowOK (lin3i48_shape.aboveRow k i)) ->
 lin3i48_level.closedW n z.
Proof.
 intros m k q C d r K W U J F E T X R3 R4 A.
 assert (K7:7<=k) by lia.
 pose proof (root_before n z K) as Bq. fold k C q in Bq.
 pose proof (lin3w01_seed.first_rows k K7 F Bq) as Rows.
 unfold lin3i48_level.closedW. cbv zeta. fold m k q C d r.
 split;[exact W|]. split;[exact (trail_count n z K)|]. split;[exact Rows|].
 split;[exact (conj U (conj J (marker_ceiling n z K)))|].
 split;[exact F|]. split;[exact (lin3w01_closed.half_even C E)|]. split;[exact Bq|]. split;[exact T|].
 split;[exact (lin3v10_gen.horizon_call k K7)|]. exact (conj X (conj R3 (conj R4 A))).
Qed.
