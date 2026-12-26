From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e659_bound lin3e671_law lin3e699_guard lin3e705_end lin3e714_train lin3i22_rear lin3i48_level lin3r_rules lin3v04_band lin3v05_end lin3v06_coarse lin3v08_fold lin3v14_cross lin3v14_face lin3v14_twin.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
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
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e705_end.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation guardsF := lin3v14_face.guardsF.
Local Notation shapeF := lin3v14_face.shapeF.
Lemma turns_four_any n z : level n=z+7 -> 4<=lin3v08_fold.uT n.
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (Nat.pow_nonzero 4 (5+z) ltac:(lia)) as P0.
 unfold lin3v08_fold.uT,turnsLeft,leftCount.
 revert R4 P0. generalize (4^(5+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 P0.
 apply Nat.div_le_lower_bound;[lia|]. destruct (Nat.even c);lia.
Qed.
Theorem merge_two_pinch_all2 n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let j:=wideMarker (lowD k 3) (lin3e504_hist.due k 0) q in
 k=z+7 -> k mod 4=2 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3v04_band.fullBand k q -> lin3v14_cross.rootF n ->
 lin3v14_twin.qeMP n+j+1<=lin3e714_train.limit (upperP k) -> (Nat.even (lin3v08_fold.uT n)=false -> 0<j) ->
 lin3i48_level.entryW n z -> shapeF n z ->
 guardsF n z (lin3v14_twin.frMP n) (lin3v14_twin.qeMP n) (S q) (mk2 C) lo hi HI fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C j Ek K4 Z1 Zc B Rt Lim Pos Ew Sh Gd Start Nx.
 exact (lin3v14_twin.merge_two_pinch_all n0 z src lo hi HI fs Ek K4 Z1 Zc B (turns_four_any n z Ek) Rt Lim Pos Ew Sh Gd Start Nx).
Qed.
