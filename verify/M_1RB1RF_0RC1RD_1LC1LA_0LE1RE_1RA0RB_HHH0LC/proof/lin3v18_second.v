From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e110_to_h08_path e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e229_to_e549_four
 e232_to_e493_land e239_to_e506_start e259_to_i38_budget e27_to_e28_merge e27_to_e38_up e343_to_e695_law e437_to_e566_core e445_to_i49_final
 e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put
 e678_to_e716_rear e732_to_v12_mid f17_to_h93_rows v15_to_x01_empty.
From L3 Require lin3e41_tow.
Import lin3e323_base lin3e530_ledger lin3e573_order lin3e594_prefix lin3e657_gap lin3e659_bound lin3e257_measured lin3e259_index lin3e437_six
 lin3e554_source lin3e668_law lin3e670_initial lin3e695_law lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e9_unit.
Import lin3b2_rle lin3e9_unit lin3e11_inv lin3e20_zone lin3e27_merge lin3e34_tr.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3e227_upper lin3e525_tick lin3e699_guard lin3e671_law lin3e786_fields lin3e787_visit lin3e786_switch lin3e223_place lin3e570_row
 lin3e504_hist lin3e716_rear lin3e716_iter.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e678_scale.dropScale tollL rootDate lin3e669_align.rootLen lin3e696_room.lastRoom rearAfter lin3e716_seed.rootSeed upperP lastTurn
 lastRear lin3e712_rest.previousGaps secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt
 lin3f01_trail.headFits.
Local Notation rootDate := lin3e671_law.rootDate.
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
Local Transparent lin3e787_visit.lastRear lin3e787_seed.seedAt.
Lemma horizon_final k : 6<=k -> horizonX k<=finalCall (rootDate k).
Proof. intro K. exact (proj1 (lin3e668_law.final_bounds k _ K (lin3e671_law.root_date k K))). Qed.
