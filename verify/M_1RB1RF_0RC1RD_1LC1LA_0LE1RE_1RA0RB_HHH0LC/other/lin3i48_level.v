From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e663_drift lin3e664_prefix lin3e664_solid lin3e668_law lin3e671_law lin3e675_zero lin3e695_law lin3e696_law lin3e699_guard lin3e705_end lin3e705_gate lin3e707_train lin3e716_turn lin3e756_wide lin3e768_choose lin3e769_width lin3e785_join lin3e786_switch lin3e786_test lin3e91_chain lin3e93_sweep lin3f27_fold lin3f27_link lin3f49_data lin3f49_tail lin3i08_pass lin3i14_e785_join lin3i14_f29_tail lin3i14_f49_tail lin3i39_rows lin3i45_band lin3i48_shape.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound lin3e663_drift lin3e664_solid lin3e664_prefix lin3e675_zero lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_turn lin3e221_loop lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_law lin3e696_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e91_chain lin3e699_guard lin3e696_law lin3e671_law lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e35_kap lin3e705_end lin3e91_chain lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e91_chain lin3e705_gate lin3e716_turn lin3i45_band lin3e93_sweep.
Local Open Scope nat_scope.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation rootDate := lin3e671_law.rootDate.
Lemma last_cons (A:Type) (l:list A) : forall a d, List.last (a::l) d=List.last l a.
Proof. induction l as [|b l IH];intros a d;[reflexivity|]. change (List.last (b::l) d=List.last (b::l) a). rewrite !IH. reflexivity. Qed.
Definition qeOf n : nat :=
 let m:=S n in let k:=level n in let q:=lastTurn k in let u:=turnsLeft m (tailPairs q) in
 lin3e456_mar.sweep_size m+PK k+3+u*(PK k+3)+tailWait q.
Definition frOf n : lin3f27_link.front :=
 let m:=S n in let k:=level n in lin3i39_rows.entryFront (negb (Nat.even (turnsLeft m (tailPairs (lastTurn k))))).
Definition closedW n z : Prop :=
 let m:=S n in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let h:=wideMarker d r q in
 let u:=turnsLeft m (tailPairs q) in let j:=wideMarker d r (S q) in
 wideFour k q /\ 2*(18+4*q)+12<=cntA m false /\
 (intact d r (S q) h /\ permit d r (S q) /\ h<=S q /\ fitsRow d r (S q) h /\ forced d r (S q) /\ digitOK d r (S q)) /\
 (4<=u /\ 0<j /\ j<=lin3e707_train.ceiling k) /\
 (lin3e695_law.rootFirst k C /\ lin3e259_index.markerAt 2 C=C/2 /\ C<=q /\ lin3e786_switch.secondToll k=true /\
  lin3e653_start.horizonX k<=lin3e668_law.finalCall C /\ lin3e768_choose.extra k=false /\
  lin3i48_shape.rowOK (lin3i48_shape.thirdRow k) /\ lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) /\
  forall i,i<z -> lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i)).
Definition entryW n z : Prop :=
 let k:=level n in
 lin3e785_join.entryPrices k z Inner /\ lin3e786_test.secondOK k=true /\ lin3e696_law.rootCase k (rootDate k).
Definition capW n i : Prop :=
 (lin3i08_pass.startMeter (S n) (Fb1R (S n))<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z.
Lemma info_shape_ice k u r z (R U:list run) :
 k=z+7 -> lin3e768_choose.extra k=false -> lin3i48_shape.rowOK (lin3i48_shape.thirdRow k) ->
 lin3i48_shape.rowOK (lin3i48_shape.fourthRow k) -> (forall i,i<z -> lin3i48_shape.rowOK (lin3i48_shape.aboveRow k i)) ->
 lin3i14_e785_join.entryInfo k true u z Inner (lin3i14_f49_tail.savedV true u r k z) R U ->
 exists w,lin3f49_tail.tenFull k z 0 w /\ lin3i14_f29_tail.stableTail true u r k z R /\
  U=lin3f27_fold.rowsRuns (lin3i48_shape.thirdRow k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)
     (runsZ (dP (lin3e584_row.profile k (S z))) w R).
Proof.
 intros Ek X T3 F A H.
 destruct (lin3i14_f49_tail.short_v k true u r z Inner R U ltac:(discriminate) H) as (_ & St & (w & w' & EU & ER & Pz & Ex)).
 replace (k-7-z) with 0 in ER,Pz,Ex by lia.
 destruct (lin3f49_data.plain_short k X) as [TS BC].
 exists w'. split;[exact Ex|]. split;[exact St|].
 rewrite <-(lin3i48_shape.rear_shape k z w' R X T3 F A). rewrite EU.
 rewrite (lin3f49_data.short_is_rear k z w R TS BC).
 replace (k-7-z) with 0 by lia. exact ER.
Qed.
