From L3 Require lin3e0_fastphi lin3e111_marg lin3e227_upper lin3e41_tow lin3e573_order lin3e594_prefix lin3e657_gap lin3e659_bound lin3e675_drop lin3e695_drop lin3e714_train lin3e715_saved lin3e716_iter lin3e717_paid lin3e725_tag lin3e93_sweep lin3e9_unit.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e0_fastphi lin3e9_unit lin3e41_tow lin3e111_marg lin3e227_upper lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop lin3e714_train lin3e715_saved lin3e717_paid lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e695_drop lin3e725_tag lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Section Row.
Variables (d:ldat) (r:Z) (u0:nat).
Hypothesis Hreg:128<=dP d.
Hypothesis Hlined:linedUp d.
Hypothesis Hpaid:forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> 0<h -> y<=limit P -> (tollL P<=x)%Z -> endBounds P y (Z.to_N (x-tollL P)).
Hypothesis Hmid:forall u y K,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> y<=limit P -> (x<tollL P)%Z -> dropAt d x K -> (BQ y<=Z.of_N (6*LpF K))%Z.
Hypothesis Hend:forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 let D:=(tollL P-x)%Z in let g:=(Z.of_N (gapAt d r u h)-4*D-12)%Z in
 u0<=u -> y<=limit P -> (AP P<x<tollL P)%Z ->
 (0<=3*D+12<=64*p4 P)%Z /\ endBounds P y (Z.to_N g).
Definition row_guards u m t :=
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ h+2<=z /\ canKeep d r v z /\ pricesFit d r v z.
Lemma row_remaining u m j :
 let gs:=skipn j (passGaps d r u m) in
 pricesFit d r u m -> length gs=m-j /\ Forall (taggedGap (dP d)) gs.
Proof.
 intros gs [L G]. split;[unfold gs;now rewrite length_skipn,L|].
 rewrite <-(firstn_skipn j _) in G. apply Forall_app in G. exact (proj2 G).
Qed.
End Row.
