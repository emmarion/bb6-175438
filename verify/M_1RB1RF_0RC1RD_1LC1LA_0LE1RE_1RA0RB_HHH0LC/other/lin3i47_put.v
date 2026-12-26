From L3 Require lin3e659_bound lin3e716_iter lin3e716_rear.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e659_bound lin3e716_rear.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt wideMarker lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Lemma put_rear d r u0 m0 q B :
 u0<=q ->
 lin3e716_rear.putRear d r (S q) (wideMarker d r q) (rearAfter d r u0 m0 (S (q-u0)) B)=
   rearAfter d r u0 m0 (S (S q)-u0) B /\
 savedCount d r u0 m0 (S (S q)-u0)=wideMarker d r (S q).
Proof.
 intro H. replace (S (S q)-u0) with (S (S (q-u0))) by lia. split.
 - transitivity (lin3e716_rear.putRear d r (u0+S (q-u0)) (savedCount d r u0 m0 (S (q-u0)))
     (rearAfter d r u0 m0 (S (q-u0)) B));[|reflexivity].
   unfold savedCount. replace (u0+S (q-u0)) with (S q) by lia. replace (u0+(q-u0)) with q by lia. reflexivity.
 - unfold savedCount. replace (u0+S (q-u0)) with (S q) by lia. reflexivity.
Qed.
