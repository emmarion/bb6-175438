From L3 Require lin3b2_rle lin3e20_zone lin3e227_upper lin3e38_lvl lin3e41_fin lin3e41_tow lin3e565_tail lin3e566_law lin3e570_row lin3e584_row lin3e653_start lin3e659_bound lin3e756_wide lin3e766_rows lin3e767_paid lin3e767_rows lin3e768_choose lin3e769_test lin3e772_index lin3e772_rows lin3e774_residue lin3e775_choice lin3e776_step lin3e785_join lin3e9_unit lin3f27_fold lin3f29_tail lin3f34_rows lin3f49_tail lin3i14_e785_join lin3i14_f29_tail lin3i14_f49_tail lin3i48_shape.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e227_upper lin3e570_row lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper.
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
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation paidRow := lin3f34_rows.paidRow.
Definition thirdSpent k : Prop :=
 let d:=lin3e41_fin.d4K k 0 0 0 in let r:=lin3e566_law.thirdValue k 0 in let y:=lin3e653_start.horizonY k in
 let m:=lin3e565_tail.thirdLength (lin3e653_start.horizonX k) in let P:=lin3e38_lvl.PL k 3 in
 y mod 4=2 /\ S y<m /\ 2*(8*k+64)<=y /\ (lin3e570_row.rowPrice d r y<lin3e227_upper.tollL P)%Z /\ (lin3e570_row.rowPrice d r y<=AP P)%Z /\
 (15*lin3e772_index.chargeAt P (lin3e570_row.rowPrice d r y)<=352*lin3e774_residue.scale P)%Z /\
 (lin3e227_upper.tollL P<=lin3e570_row.rowPrice d r (S y))%Z /\ lin3e659_bound.wideMarker d r (S y)+2<=S y/2 /\ 0<lin3e659_bound.wideMarker d r (m-1).
Section Even.
Variable k:nat.
Hypothesis E : thirdSpent k.
Lemma even_date : lin3e653_start.horizonY k mod 2=0.
Proof.
 destruct E as (M4 & _). pose proof (Nat.div_mod (lin3e653_start.horizonY k) 4 ltac:(lia)) as D.
 pose proof (Nat.div_mod (lin3e653_start.horizonY k) 2 ltac:(lia)) as D2. pose proof (Nat.mod_upper_bound (lin3e653_start.horizonY k) 2 ltac:(lia)). lia.
Qed.
Theorem extra_even : lin3e768_choose.extra k=true.
Proof.
 destruct E as (M4 & J & B & Tl & _). pose proof even_date as Ev.
 unfold lin3e768_choose.extra,lin3e768_choose.missing. cbv zeta.
 rewrite (proj2 (Nat.ltb_lt (lin3e653_start.horizonY k) (lin3e565_tail.thirdLength (lin3e653_start.horizonX k))) ltac:(lia)),(proj2 (Nat.eqb_eq _ _) Ev). change (dP (lin3e41_fin.d4K k 0 0 0)) with (lin3e38_lvl.PL k 3).
 rewrite (proj2 (Z.ltb_lt _ _) Tl). reflexivity.
Qed.
Theorem carry_even : lin3e768_choose.needsCarry k=false.
Proof. destruct E as (M4 & _). unfold lin3e768_choose.needsCarry. rewrite M4. reflexivity. Qed.
Theorem short_even : lin3e775_choice.takeShort k=false.
Proof.
 destruct E as (_ & _ & _ & _ & _ & Tr & _). unfold lin3e775_choice.takeShort. rewrite extra_even. cbn [andb].
 apply Z.ltb_ge. exact Tr.
Qed.
Theorem rows_even z w R :
 lin3e776_step.shortRows k z w R=lin3e767_paid.paidThird k (lin3e767_rows.aboveSaved k z (k-7-z) w R).
Proof.
 unfold lin3e776_step.shortRows. rewrite short_even. unfold lin3e772_rows.mergeRows.
 destruct (lin3e769_test.bandCheck k);[|rewrite carry_even;reflexivity].
 unfold lin3e768_choose.rear. rewrite extra_even,carry_even. reflexivity.
Qed.
Theorem rear_even T : lin3e768_choose.rear k T=lin3e767_paid.paidThird k T.
Proof. unfold lin3e768_choose.rear. rewrite extra_even,carry_even. reflexivity. Qed.
Theorem rear_shapeE z w (R:list run) :
 lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) -> (forall i,i<z -> lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i)) ->
 lin3e767_paid.paidThird k (lin3e767_rows.aboveSaved k z 0 w R)=
 rowsRuns (paidRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ (dP (lin3e584_row.profile k (S z))) w R).
Proof.
 intros F A.
 unfold lin3e767_rows.aboveSaved,lin3e766_rows.shiftRuns. cbv zeta.
 replace (S z+0) with (S z) by lia.
 rewrite (lin3i48_shape.above_shape k z _ F A).
 rewrite (lin3f34_rows.paid_third_rows k _ even_date). reflexivity.
Qed.
End Even.
Theorem info_shapeE k t u r z (R U:list run) :
 k=z+7 -> thirdSpent k -> lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) ->
 (forall i,i<z -> lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i)) ->
 lin3e785_join.entryInfo k t u z lin3e756_wide.Inner (lin3f49_tail.savedV t u r k z) R U ->
 exists w,lin3f49_tail.tenFull k z 0 w /\ lin3f29_tail.stableTail t u r k z R /\
  U=rowsRuns (paidRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ (dP (lin3e584_row.profile k (S z))) w R).
Proof.
 intros Ek X F A H.
 destruct (lin3f49_tail.short_v k t u r z lin3e756_wide.Inner R U ltac:(discriminate) H) as (_ & St & (w & w' & EU & ER & Pz & Ex)).
 replace (k-7-z) with 0 in ER,Pz,Ex by lia.
 exists w'. split;[exact Ex|]. split;[exact St|].
 rewrite <-(rear_shapeE k X z w' R F A). rewrite EU,(rows_even k X z w R).
 replace (k-7-z) with 0 by lia. rewrite <-!(rear_even k X). exact ER.
Qed.
Theorem info_shape_iceE k u r z (R U:list run) :
 k=z+7 -> thirdSpent k -> lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) ->
 (forall i,i<z -> lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i)) ->
 lin3i14_e785_join.entryInfo k true u z lin3e756_wide.Inner (lin3i14_f49_tail.savedV true u r k z) R U ->
 exists w,lin3f49_tail.tenFull k z 0 w /\ lin3i14_f29_tail.stableTail true u r k z R /\
  U=rowsRuns (paidRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ (dP (lin3e584_row.profile k (S z))) w R).
Proof.
 intros Ek X F A H.
 destruct (lin3i14_f49_tail.short_v k true u r z lin3e756_wide.Inner R U ltac:(discriminate) H) as (_ & St & (w & w' & EU & ER & Pz & Ex)).
 replace (k-7-z) with 0 in ER,Pz,Ex by lia.
 exists w'. split;[exact Ex|]. split;[exact St|].
 rewrite <-(rear_shapeE k X z w' R F A). rewrite EU,(rows_even k X z w R).
 replace (k-7-z) with 0 by lia. rewrite <-!(rear_even k X). exact ER.
Qed.
