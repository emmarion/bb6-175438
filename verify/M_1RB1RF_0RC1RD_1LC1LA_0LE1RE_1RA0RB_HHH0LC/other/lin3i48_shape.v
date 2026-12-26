From L3 Require lin3b2_rle lin3e20_zone lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e565_tail lin3e570_row lin3e572_depth lin3e572_real lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e716_iter lin3e720_land lin3e729_caller lin3e729_slots lin3e756_wide lin3e765_back lin3e766_base lin3e766_rows lin3e766_view lin3e767_back lin3e767_four lin3e767_rows lin3e768_choose lin3e785_join lin3e786_switch lin3e787_visit lin3f27_fold lin3f27_link lin3f29_tail lin3f49_data lin3f49_tail lin3i08_join lin3i08_ten lin3i11_shape.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e570_row lin3e584_plan lin3e584_row lin3e756_wide lin3b2_rle lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e765_back lin3e766_rows lin3e767_four lin3e767_back lin3e767_rows.
From Coq Require Import String.
From L3 Require Import lin3e785_join lin3e671_law lin3e699_guard lin3e786_switch lin3e787_visit.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastTurn lastRear lin3e787_stop.chooseStop lin3e699_pin.measured entryPrices lin3e786_test.secondOK lin3e696_law.rootCase lin3e716_rise.rootRear.
From L3 Require Import lin3e223_place lin3e257_measured lin3e259_index.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRear lin3f01_site.tailSite lin3e787_stop.chooseStop lin3e699_pin.measured entryPrices lin3e786_test.secondOK lin3e696_law.rootCase lin3e716_rise.rootRear.
Local Notation rowD := lin3f27_fold.rowD.
Definition cutOK (d:ldat) (r:Z) (u m:nat) : Prop :=
 u=m \/ (lin3e227_upper.tollL (dP d)<=lin3e570_row.rowPrice d r u)%Z.
Lemma retry_row d r u m T : cutOK d r u m ->
 lin3e766_view.retryRow d r u m T=lin3f27_link.rowRuns d r u m (lin3e729_caller.returnFields d r u) T.
Proof. intros [->|H];[apply lin3i11_shape.retry_cut|apply lin3i11_shape.retry_paid;exact H]. Qed.
Definition secondRow k : rowD :=
 let d:=lin3e437_six.secondD k in let r:=lin3e554_source.initialUpper k in let x:=lin3e653_start.horizonX k in
 (d,r,x,S (lin3e668_law.finalCall (lin3e671_law.rootDate k)),lin3e729_caller.returnFields d r x).
Definition thirdRow k : rowD :=
 let d:=lin3e572_depth.desc (lin3e572_real.thirdData k 0) in let r:=lin3e572_depth.base (lin3e572_real.thirdData k 0) in
 (d,r,lin3e653_start.horizonY k,lin3e565_tail.thirdLength (lin3e653_start.horizonX k),
  lin3e729_caller.returnFields d r (lin3e653_start.horizonY k)).
Definition fourthRow k : rowD :=
 let d:=lin3e584_row.profile k 0 in let r:=lin3e584_plan.amount k 0 in
 (d,r,lin3e653_site.fourthAge k,lin3e565_tail.thirdLength (lin3e653_start.horizonY k),
  lin3e729_caller.returnFields d r (lin3e653_site.fourthAge k)).
Definition aboveRow k i : rowD :=
 let d:=lin3e584_row.profile k (S i) in let r:=lin3e584_plan.amount k (S i) in let m:=lin3e765_back.indexAge k i in
 let u:=lin3e653_find.limitAt d r m in (d,r,u,m,lin3e729_caller.returnFields d r u).
Fixpoint aboveRows k z : list rowD :=
 match z with 0=>[] | S i=>List.app (aboveRows k i) [aboveRow k i] end.
Definition rowOK (w:rowD) : Prop := let '(d,r,u,m,_):=w in cutOK d r u m.
Definition rowsOf k z : list rowD := secondRow k::thirdRow k::fourthRow k::aboveRows k z.
Definition rootRow k : rowD :=
 (lowD k 3,lin3e504_hist.due k 0,lin3e671_law.rootDate k,S (S (lastTurn k)),
  lin3e720_land.slots k (lin3e671_law.rootDate k)).
Lemma above_len k z : Datatypes.length (aboveRows k z)=z.
Proof. induction z as [|z IH];[reflexivity|]. cbn [aboveRows]. rewrite List.length_app,IH. cbn. lia. Qed.
Lemma rows_len k z : Datatypes.length (rowsOf k z)=3+z.
Proof. unfold rowsOf. cbn [Datatypes.length]. rewrite above_len. reflexivity. Qed.
Lemma runs_app ws1 : forall ws2 (X:list run),
 lin3f27_fold.rowsRuns (List.app ws1 ws2) X=lin3f27_fold.rowsRuns ws1 (lin3f27_fold.rowsRuns ws2 X).
Proof.
 induction ws1 as [|[[[[d r] u] m] v] ws1 IH];intros ws2 X;[reflexivity|].
 cbn [List.app lin3f27_fold.rowsRuns]. rewrite IH. reflexivity.
Qed.
Lemma above_shape k z : forall T,
 rowOK (fourthRow k) -> (forall i,i<z -> rowOK (aboveRow k i)) ->
 lin3e767_back.aboveRuns k z T=lin3f27_fold.rowsRuns (fourthRow k::aboveRows k z) T.
Proof.
 induction z as [|z IH];intros T F A.
 - cbn [lin3e767_back.aboveRuns aboveRows]. unfold lin3e767_four.fourthRear,lin3e766_base.fourthRuns.
   change (runsZ (Pnx (dP (lin3e584_row.profile k 0))) [] T) with T.
   unfold fourthRow,rowOK in *. cbv zeta in *. rewrite (retry_row _ _ _ _ T F). reflexivity.
 - cbn [lin3e767_back.aboveRuns aboveRows]. cbv zeta.
   rewrite (IH _ F (fun i H=>A i ltac:(lia))).
   pose proof (A z ltac:(lia)) as Az. unfold aboveRow,rowOK in Az. cbv zeta in Az.
   rewrite (retry_row _ _ _ _ T Az).
   change (fourthRow k::List.app (aboveRows k z) [aboveRow k z]) with (List.app (fourthRow k::aboveRows k z) [aboveRow k z]).
   rewrite runs_app. reflexivity.
Qed.
Theorem rear_shape k z w (R:list run) :
 lin3e768_choose.extra k=false -> rowOK (thirdRow k) -> rowOK (fourthRow k) -> (forall i,i<z -> rowOK (aboveRow k i)) ->
 lin3e768_choose.rear k (lin3e767_rows.aboveSaved k z 0 w R)=
 lin3f27_fold.rowsRuns (thirdRow k::fourthRow k::aboveRows k z) (runsZ (dP (lin3e584_row.profile k (S z))) w R).
Proof.
 intros X T3 F A. unfold lin3e768_choose.rear. rewrite X.
 unfold lin3e767_rows.aboveSaved,lin3e766_rows.shiftRuns. cbv zeta.
 replace (S z+0) with (S z) by lia.
 rewrite (above_shape k z _ F A). unfold lin3e766_base.thirdRuns.
 unfold thirdRow,rowOK in T3. cbv zeta in T3. rewrite (retry_row _ _ _ _ _ T3). reflexivity.
Qed.
Theorem info_shape k t u r z (R U:list run) :
 k=z+7 -> lin3e768_choose.extra k=false -> rowOK (thirdRow k) -> rowOK (fourthRow k) ->
 (forall i,i<z -> rowOK (aboveRow k i)) ->
 entryInfo k t u z Inner (lin3f49_tail.savedV t u r k z) R U ->
 exists w,lin3f49_tail.tenFull k z 0 w /\ lin3f29_tail.stableTail t u r k z R /\
  U=lin3f27_fold.rowsRuns (thirdRow k::fourthRow k::aboveRows k z) (runsZ (dP (lin3e584_row.profile k (S z))) w R).
Proof.
 intros Ek X T3 F A H.
 destruct (lin3f49_tail.short_v k t u r z Inner R U ltac:(discriminate) H) as (_ & St & (w & w' & EU & ER & Pz & Ex)).
 replace (k-7-z) with 0 in ER,Pz,Ex by lia.
 destruct (lin3f49_data.plain_short k X) as [TS BC].
 exists w'. split;[exact Ex|]. split;[exact St|].
 rewrite <-(rear_shape k z w' R X T3 F A). rewrite EU.
 rewrite (lin3f49_data.short_is_rear k z w R TS BC).
 replace (k-7-z) with 0 by lia. exact ER.
Qed.
Theorem rear_rows k (U:list run) ws (T:list run) :
 let C:=lin3e671_law.rootDate k in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 lin3e695_law.rootFirst k C -> markerAt 2 C=C/2 ->
 lin3e786_switch.secondToll k=true -> lin3e653_start.horizonX k<=lin3e668_law.finalCall C ->
 U=lin3f27_fold.rowsRuns ws T ->
 lin3e787_visit.lastRear k U=
 lin3e716_iter.rearAfter d r C (C/2) (S (lastTurn k-C))
  (lin3e729_slots.slotRuns (dP d) (lin3e720_land.slots k C) (lin3f27_fold.rowsRuns (secondRow k::ws) T)).
Proof.
 intros C d r F Mk Toll L EU.
 rewrite (lin3i08_join.first_rear k U F). fold C d r. rewrite Mk.
 rewrite (lin3i08_ten.bottom_rows k ws T U Toll L EU). reflexivity.
Qed.
Lemma liftP_S n : forall P,lin3f27_fold.liftP (S n) P=Pnx (lin3f27_fold.liftP n P).
Proof. induction n as [|n IH];intro P;[reflexivity|]. change (lin3f27_fold.liftP (S (S n)) P) with (lin3f27_fold.liftP (S n) (Pnx P)). rewrite IH. reflexivity. Qed.
Lemma scale_top k z : lin3f27_fold.liftP (3+z) (Pnx (upperP k))=dP (lin3e584_row.profile k (S z)).
Proof.
 induction z as [|z IH].
 - reflexivity.
 - replace (3+S z) with (S (3+z)) by lia. rewrite liftP_S,IH. reflexivity.
Qed.
