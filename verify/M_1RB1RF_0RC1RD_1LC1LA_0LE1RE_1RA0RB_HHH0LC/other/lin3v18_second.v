From L3 Require lin3b2_rle lin3e11_inv lin3e20_zone lin3e223_place lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e27_merge lin3e323_base lin3e34_tr lin3e41_tow lin3e437_six lin3e504_hist lin3e525_tick lin3e530_ledger lin3e554_source lin3e570_row lin3e573_order lin3e594_prefix lin3e653_start lin3e657_gap lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e699_guard lin3e716_iter lin3e716_rear lin3e720_land lin3e729_caller lin3e729_slots lin3e766_place lin3e766_roll lin3e766_turn lin3e766_view lin3e767_fund lin3e767_resume lin3e767_walk lin3e786_fields lin3e786_switch lin3e787_seed lin3e787_visit lin3e9_unit lin3f27_fold lin3f27_link lin3i08_join lin3v15_empty.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e34_tr lin3e41_tow lin3e227_upper lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e657_gap lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker valueAt lin3e678_scale.dropScale tollL.
From L3 Require Import lin3e716_rear lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist lin3e554_source lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_unit lin3e11_inv lin3e20_zone lin3e27_merge lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e227_upper lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law lin3e786_fields lin3e787_visit.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e570_row lin3e504_hist lin3e716_rear lin3e716_iter.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation passGaps := lin3e594_prefix.passGaps.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Notation rearAfter := lin3e716_iter.rearAfter.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation afterPasses := lin3e766_roll.afterPasses.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation finalCall := lin3e668_law.finalCall.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation returnFields := lin3e729_caller.returnFields.
Local Notation secondToll := lin3e786_switch.secondToll.
Local Notation rowRuns := lin3f27_link.rowRuns.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Transparent lin3e594_prefix.passGaps lin3e573_order.valueAt.
Lemma gaps_snoc d r u h : passGaps d r (S u) (S h)=passGaps d r (S u) h++[gapAt d r (S u) h].
Proof.
 unfold lin3e594_prefix.passGaps,lin3e594_prefix.saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged,
   lin3e657_gap.gapAt,lin3e573_order.valueAt,gapsOf.
 rewrite seq_S,!map_app. reflexivity.
Qed.
Lemma gaps_len d r u h : length (passGaps d r u h)=h.
Proof.
 unfold lin3e594_prefix.passGaps,lin3e594_prefix.saved,lin3e530_ledger.ledger,gapsOf.
 rewrite !length_map,length_seq. reflexivity.
Qed.
Local Opaque lin3e594_prefix.passGaps lin3e573_order.valueAt.
Definition layerOK d r u h : Prop :=
 let w:=wideMarker d r u in
 w+2<=S h \/ (w<S h /\ (tollL (dP d)<=lin3e573_order.valueAt d r u w)%Z).
Lemma put_snoc d r u h B :
 layerOK d r (S u) h ->
 lin3e716_rear.putRear d r (S u) h (trailRuns [gapAt d r (S u) h] B)=lin3e716_rear.putRear d r (S u) (S h) B.
Proof.
 unfold layerOK. cbv zeta. intro L. unfold lin3e716_rear.putRear. cbv zeta.
 destruct (Z.leb_spec (tollL (dP d)) (lin3e573_order.valueAt d r (S u) (wideMarker d r (S u)))) as [Pay|Lean].
 - f_equal. unfold lin3e716_rear.remainderAt. rewrite gaps_snoc,skipn_app,gaps_len.
   replace (wideMarker d r (S u)-h) with 0 by lia. cbn [skipn]. symmetry. apply lin3e323_base.split_trail.
 - f_equal. unfold lin3e716_rear.remainderAt. rewrite gaps_snoc,skipn_app,gaps_len.
   replace (S (wideMarker d r (S u))-h) with 0 by lia. cbn [skipn]. symmetry. apply lin3e323_base.split_trail.
Qed.
Local Transparent lin3e716_iter.rearAfter.
Lemma rear_snoc d r u h a B :
 layerOK d r (S u) h ->
 rearAfter d r (S u) h (S a) (trailRuns [gapAt d r (S u) h] B)=rearAfter d r (S u) (S h) (S a) B.
Proof.
 intro L. induction a as [|a IH].
 - cbn [lin3e716_iter.rearAfter lin3e716_iter.savedCount]. rewrite Nat.add_0_r. apply put_snoc. exact L.
 - change (rearAfter d r (S u) h (S (S a)) (trailRuns [gapAt d r (S u) h] B)) with
     (lin3e716_rear.putRear d r (S u+S a) (savedCount d r (S u) h (S a))
        (rearAfter d r (S u) h (S a) (trailRuns [gapAt d r (S u) h] B))).
   rewrite IH. reflexivity.
Qed.
Local Opaque lin3e716_iter.rearAfter.
Local Transparent lin3e716_iter.rearAfter.
Lemma after_snoc d r u h m B :
 S u<=m -> (S u<m -> layerOK d r (S u) h) ->
 afterPasses d r (S u) h m (trailRuns [gapAt d r (S u) h] B)=afterPasses d r (S u) (S h) m B.
Proof.
 intros Le L. unfold lin3e766_roll.afterPasses. destruct (m-S u) as [|a] eqn:E.
 - assert (m=S u) by lia. subst m. cbn [lin3e716_iter.rearAfter lin3e716_iter.savedCount].
   rewrite gaps_snoc. symmetry. apply lin3e323_base.split_trail.
 - rewrite (rear_snoc d r u h a B (L ltac:(lia))). reflexivity.
Qed.
Local Opaque lin3e716_iter.rearAfter.
Definition crossFields k : lin3e257_budget.fields :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let P:=dP d in
 let '(j,G,_,b):=returnFields d r x in
 (S j,sixGap P,Some (Z.to_N (Z.of_N G-4+4*rowPrice d r x-KR P-tollL P)),b).
Definition spentFields k : lin3e257_budget.fields :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let P:=dP d in
 let y:=rowPrice d r x in
 (fst (fst (fst (returnFields d r x))),Z.to_N ((128*4^Z.of_nat P+1)*y+OGc (S P) (KR P) true),None,
  Some (Z.to_N (Z.of_N (lin3e767_fund.slotFee d r x)-4-MRof P y))).
Definition lowSlot k : lin3e257_budget.fields :=
 if horizonX k mod 2 =? 1 then crossFields k else spentFields k.
Definition secondLow k : lin3f27_fold.rowD :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 (d,r,S x,S (finalCall (rootDate k)),lowSlot k).
Definition lowOK k : Prop :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 x mod 2=1 ->
 (rowPrice d r x<=AP (dP d))%Z /\ (x<finalCall (rootDate k) -> layerOK d r (S x) (x/2)).
Local Transparent lin3e786_switch.secondOut lin3e786_switch.secondToll lin3e766_view.retryRow lin3e767_resume.afterPaid lin3e573_order.valueAt lin3e570_row.rowPrice.
Lemma price_gap d r x :
 Z.to_N (KR (dP d)+4-3*rowPrice d r x)=gapAt d r (S x) (x/2).
Proof.
 unfold lin3e657_gap.gapAt,lin3e570_row.rowPrice,lin3e573_order.valueAt. rewrite Nat.sub_succ,Nat.sub_0_r. reflexivity.
Qed.
Theorem second_low_even k C U :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalCall C in
 secondToll k=false -> x mod 2=0 ->
 lin3e786_switch.secondOut k C U=rowRuns d r (S x) (S m) (spentFields k) U.
Proof.
 intros d r x m Toll Ev. unfold lin3e786_switch.secondOut. rewrite Toll. fold x.
 replace (x mod 2 =? 1) with false by (symmetry;apply Nat.eqb_neq;lia).
 unfold lin3e767_resume.afterPaid,lin3f27_link.rowRuns,spentFields,lin3e767_walk.spentSlot,lin3e729_slots.slotRuns.
 cbv zeta. fold d r x m.
 replace (S x/2) with (x/2).
 2:{ pose proof (Nat.div_mod_eq x 2). pose proof (Nat.div_mod_eq (S x) 2).
     pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). lia. }
 reflexivity.
Qed.
Theorem second_low_odd k C U :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalCall C in
 secondToll k=false -> x mod 2=1 -> x<=m -> (rowPrice d r x<=AP (dP d))%Z ->
 (x<m -> layerOK d r (S x) (x/2)) ->
 lin3e786_switch.secondOut k C U=rowRuns d r (S x) (S m) (crossFields k) U.
Proof.
 intros d r x m Toll Odd Le Cap Lay. unfold lin3e786_switch.secondOut. rewrite Toll. fold x.
 replace (x mod 2 =? 1) with true by (symmetry;apply Nat.eqb_eq;exact Odd).
 assert (Cheap:=Toll). unfold lin3e786_switch.secondToll in Cheap. cbv zeta in Cheap. fold d r x in Cheap.
 apply Z.leb_gt in Cheap.
 unfold lin3e766_view.retryRow,lin3e766_roll.returnedRuns,crossFields. cbv zeta. fold d r x m.
 rewrite (proj2 (Nat.ltb_lt x (S m)) ltac:(lia)),(proj2 (Z.ltb_lt _ _) Cheap). cbn [andb].
 destruct (returnFields d r x) as [[[j G] a] b].
 unfold lin3e766_turn.spareRear. cbv zeta. rewrite (proj2 (Z.leb_le _ _) Cap).
 unfold lin3e766_place.crossedRear,lin3e766_place.crossed,lin3f27_link.rowRuns,lin3e729_slots.slotRuns. cbv zeta.
 cbn [runsZ]. rewrite price_gap.
 replace (S x/2) with (S (x/2)).
 2:{ pose proof (Nat.div_mod_eq x 2). pose proof (Nat.div_mod_eq (S x) 2).
     pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)). lia. }
 change (trailRuns [gapAt d r (S x) (x/2);sixGap (dP d)] ?X) with
   (trailRuns [gapAt d r (S x) (x/2)] (trailRuns [sixGap (dP d)] X)).
 rewrite (after_snoc d r x (x/2) (S m) _ ltac:(lia) (fun H=>Lay ltac:(lia))). reflexivity.
Qed.
Local Opaque lin3e786_switch.secondOut lin3e786_switch.secondToll lin3e766_view.retryRow lin3e767_resume.afterPaid lin3e573_order.valueAt lin3e570_row.rowPrice.
Theorem second_low k C U :
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let m:=finalCall C in
 C=rootDate k -> secondToll k=false -> x<=m -> lowOK k ->
 lin3e786_switch.secondOut k C U=rowRuns d r (S x) (S m) (lowSlot k) U.
Proof.
 intros d r x m -> Toll Le Ok. unfold lowSlot. fold x.
 destruct (Nat.eqb_spec (x mod 2) 1) as [Odd|Ev].
 - destruct (Ok Odd) as [Cap Lay]. exact (second_low_odd k _ U Toll Odd Le Cap Lay).
 - apply second_low_even;[exact Toll|].
   pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). fold x. lia.
Qed.
Lemma bottom_rows_low k ws T U :
 let C:=rootDate k in
 secondToll k=false -> horizonX k<=finalCall C -> lowOK k -> U=lin3f27_fold.rowsRuns ws T ->
 lin3e786_fields.rootBottom k U=
 slotRuns (upperP k) (lin3e720_land.slots k C) (lin3f27_fold.rowsRuns (secondLow k::ws) T).
Proof.
 intros C Toll L Ok ->. rewrite lin3i08_join.bottom_slots. fold C.
 rewrite (second_low k C _ eq_refl Toll L Ok). reflexivity.
Qed.
Theorem rear_rows_low k (U:list run) ws (T:list run) :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 lin3e695_law.rootFirst k C ->
 secondToll k=false -> horizonX k<=finalCall C -> lowOK k ->
 U=lin3f27_fold.rowsRuns ws T ->
 lin3e787_visit.lastRear k U=
 rearAfter d r C (mk2 C) (S (lastTurn k-C))
  (slotRuns (dP d) (lin3e720_land.slots k C) (lin3f27_fold.rowsRuns (secondLow k::ws) T)).
Proof.
 intros C d r F Toll L Ok EU.
 rewrite (lin3i08_join.first_rear k U F). fold C d r.
 rewrite (bottom_rows_low k ws T U Toll L Ok EU). reflexivity.
Qed.
Local Transparent lin3e787_visit.lastRear lin3e787_seed.seedAt.
Theorem empty_rear_low k (U:list run) ws (T:list run) :
 let C:=rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 7<=k -> lin3e670_initial.rootEmpty k C ->
 secondToll k=false -> horizonX k<=finalCall C -> lowOK k ->
 U=lin3f27_fold.rowsRuns ws T ->
 lin3e787_visit.lastRear k U=
 rearAfter d r (S C) (S (mk2 C)) (S (lastTurn k-S C))
  (slotRuns (dP d) (lin3v15_empty.emptySlot k) (lin3f27_fold.rowsRuns (secondLow k::ws) T)).
Proof.
 intros C d r K E Toll L Ok ->.
 destruct (lin3v15_empty.empty_not_first k C K E) as [NF NU].
 unfold lin3e787_visit.lastRear,lin3e787_seed.seedAt,lin3v15_empty.emptySlot. cbv zeta. fold C d r.
 destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|].
 destruct (lin3e787_seed.full_dec k C) as [X|_];[contradiction|].
 destruct (lin3e720_land.slots k C) as [[[n G] a] b].
 rewrite (second_low k C _ eq_refl Toll L Ok).
 reflexivity.
Qed.
Lemma horizon_final k : 7<=k -> horizonX k<=finalCall (rootDate k).
Proof. intro K. exact (proj1 (lin3e668_law.final_bounds k _ K (lin3e671_law.root_date k K))). Qed.
