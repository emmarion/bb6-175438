From L3 Require lin3e137_cnt lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e257_measured lin3e259_index lin3e41_tow lin3e504_hist lin3e659_bound lin3e671_law lin3e695_law lin3e699_guard lin3e700_space lin3e705_end lin3e707_train lin3e716_fields lin3e716_iter lin3e720_land lin3e729_slots lin3e786_fields lin3e786_switch lin3e787_seed lin3e787_stop lin3e787_visit lin3f01_guard.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e659_bound lin3e671_law lin3e707_train.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e259_index lin3e695_law lin3e716_fields.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e705_end lin3f01_guard lin3e787_stop lin3e700_space lin3e223_cycle lin3e221_blocks lin3e227_relay lin3e223_place lin3e221_loop lin3e137_cnt lin3e699_guard.
Local Open Scope nat_scope.
Lemma root_scale k : dP (lowD k 3)=upperP k.
Proof. reflexivity. Qed.
Local Transparent lin3e787_visit.lastRear lin3e787_seed.seedAt lin3e786_fields.rootBottom.
Lemma first_rear k U :
 let C:=rootDate k in
 lin3e695_law.rootFirst k C ->
 lin3e787_visit.lastRear k U=
 rearAfter (lowD k 3) (lin3e504_hist.due k 0) C (markerAt 2 C) (S (lastTurn k-C)) (lin3e786_fields.rootBottom k U).
Proof.
 intros C F. unfold lin3e787_visit.lastRear,lin3e787_seed.seedAt. cbv zeta. fold C.
 destruct (lin3e787_seed.first_dec k C) as [_|N];[reflexivity|contradiction].
Qed.
Lemma bottom_slots k U :
 lin3e786_fields.rootBottom k U=
 lin3e729_slots.slotRuns (upperP k) (lin3e720_land.slots k (rootDate k)) (lin3e786_switch.secondOut k (rootDate k) U).
Proof.
 unfold lin3e786_fields.rootBottom,lin3e716_fields.originalRear,lin3e729_slots.slotRuns. cbv zeta.
 destruct (lin3e720_land.slots k (rootDate k)) as [[[a G] x] b]. reflexivity.
Qed.
Definition trailOK n : Prop :=
 let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let u:=turnsLeft m (S (18+4*q)) in let j:=wideMarker d r q in
 partialSpace n q /\ 2*(18+4*q)+12<=cntA m false /\
 tailArith k q CrossTwo /\
 gates k (20+8*q+8) (S (S (3+2*q))) /\
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))) /\
 4<=u /\ (Nat.even u=true -> 0<j) /\ j<=lin3e707_train.ceiling k.
