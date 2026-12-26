From L3 Require lin3e227_upper lin3e318_three lin3e41_tow lin3e570_row lin3e659_bound lin3e663_rate lin3e695_edge lin3e716_iter lin3e725_tag lin3e729_row lin3e9_unit lin3f56_lean lin3f57_rear lin3f58_keep lin3h97_row lin3h97_scan.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e41_tow lin3e227_upper lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e318_three lin3e663_rate.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e570_row lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
From L3 Require Import lin3e659_bound lin3e716_iter.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e725_tag.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA rearAfter lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Import ListNotations.
From L3 Require Import lin3f57_rear.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3f56_lean lin3e716_iter lin3e318_three lin3e725_tag lin3e695_edge lin3e663_rate lin3f58_keep lin3f57_rear.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt.
Local Open Scope nat_scope.
Theorem row_form d r i u m :
 plainRow d r -> rapid d -> clearOK d r u -> 128<=dP d -> 3<=u -> u<m ->
 lin3e729_row.readyRow d r i u m -> 2<=retreat i ->
 (tollL (dP d)<=rowPrice d r u)%Z -> rowFund d r (u-1) ->
 wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) ->
 lin3h97_row.rowOK d r u /\ lin3h97_scan.guardsW d r u (u/2) (m-u) /\
 pricesFit d r m (savedCount d r u (u/2) (m-u)) /\
 savedCount d r u (u/2) (m-u)=wideMarker d r (m-1).
Proof.
 intros A Rp Cl L U3 J Rd R2 Toll Fund H0 Last.
 destruct (Rd J) as (V & Li & _ & Du & Line & Mk).
 destruct (lean_triple d r u A Rp U3 Cl) as (Hp & Hm & He).
 pose proof (proj2 (first_iff d r u V Rp) Toll) as Fi.
 pose proof (forced_fit d r u Rp Fi) as Fo.
 assert (Kp:shortKeep d r u (m-u)).
 { split;[exists i;exact Li|]. split;[exact Du|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk|].
   refine (markers_from_last d r u (m-u) i V Li R2 Fo H0 _).
   intros _. replace (u+(m-u)-1) with (m-1) by lia. exact Last. }
 assert (M:(dM d<=AP (dP d))%Z) by (destruct Rp as (_ & _ & _ & X & _);exact X).
 pose proof (guards_from_keep d r u (m-u) A Rp M ltac:(lia) Fund Kp) as Gd.
 assert (Sv:savedCount d r u (u/2) (m-u)=wideMarker d r (m-1)).
 { destruct (m-u) as [|t] eqn:E;[lia|]. cbn [savedCount]. f_equal. lia. }
 split;[exact (conj L (conj Line (conj Hp (conj Hm He))))|].
 split;[exact (lin3h97_scan.guards_weak d r u (u/2) (m-u) Gd)|].
 split;[|exact Sv]. rewrite Sv.
 pose proof (emitted_tags d r (m-1) A) as T. replace (S (m-1)) with m in T by lia. exact T.
Qed.
