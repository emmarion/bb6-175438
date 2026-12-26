From L3 Require lin3e20_zone lin3e227_upper lin3e41_tow lin3e525_tick lin3e572_start lin3e584_row lin3e640_edge lin3e735_read lin3e735_train lin3e739_pay lin3f49_tail lin3f59_rows lin3h100_tail lin3h100_zone lin3i13_top.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_row lin3e640_edge.
Import ListNotations.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e787_stop.chooseStop lin3e699_pin.measured lin3e785_join.entryPrices lin3e786_test.secondOK lin3e696_law.rootCase lin3e716_rise.rootRear.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e787_stop.chooseStop lin3e699_pin.measured lin3e785_join.entryPrices lin3e786_test.secondOK lin3e696_law.rootCase lin3e716_rise.rootRear.
Theorem top_fullT k z w :
 let d:=lin3e584_row.profile k (S z) in let P:=dP d in let C:=Pnx P in
 7<=k -> z+7<=k -> lin3f49_tail.tenFull k z 0 w ->
 exists gs yy g u,
  w=(List.app gs [lin3e525_tick.sixGap P],Some yy,Some g)::lin3e572_start.singleton C u /\
  128<=P /\ lin3i13_top.topFacts P gs yy g /\ Forall (lin3h100_zone.between P P) gs /\
  lin3e739_pay.looseBand C (Z.to_N (u-lin3e227_upper.tollL C)).
Proof.
 intros d P C K Z0 (s & p & v & St & Band & Ten & Ex & LP).
 replace (S z+0) with (S z) in * by lia. cbv zeta in St,Band. cbn [lin3e640_edge.lastPhase] in Ten,Ex,LP.
 destruct (lin3f59_rows.origin_basic k z K Z0) as (A & M & L & R & _).
 destruct (lin3i13_top.top_pin _ _ s p v w R A M L St Band Ten Ex LP) as (Ew & TF & LB).
 pose proof (lin3e735_train.original_prices _ _ 10 A ltac:(lia) (lin3e735_read.marker_room _ R M)
   (proj2 LP 9 ltac:(lia))) as Tg.
 do 4 eexists. split;[exact Ew|]. split;[exact L|]. split;[exact TF|]. split;[|exact LB].
 exact (Forall_impl _ (fun g H=>lin3h100_tail.tagged_between _ g H) (proj2 Tg)).
Qed.
