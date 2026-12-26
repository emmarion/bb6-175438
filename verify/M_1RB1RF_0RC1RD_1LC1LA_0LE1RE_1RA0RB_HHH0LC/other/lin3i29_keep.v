From L3 Require lin3e227_upper lin3e318_three lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_row lin3e659_bound lin3e663_rate lin3e695_edge lin3e729_caller lin3e729_row lin3f57_rear lin3f58_keep lin3f68_rooms.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e227_upper lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
From L3 Require Import lin3e318_three lin3e663_rate.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e565_tail lin3e565_seed lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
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
From L3 Require Import lin3e659_bound.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter lin3e653_start.horizonX.
From L3 Require Import lin3e729_caller.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Import ListNotations.
From L3 Require Import lin3f57_rear.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e570_row lin3e659_bound lin3e729_caller lin3e318_three lin3e695_edge lin3e663_rate lin3f58_keep lin3f57_rear lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker lin3e573_order.valueAt rowPrice tollL rowFund returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg lin3e653_find.limitAt.
From L3 Require Import lin3e729_row.
Local Open Scope nat_scope.
Local Transparent lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront.
Lemma keep_from d r i u m :
 rapid d -> readyRow d r i u m -> u<m -> 2<=retreat i ->
 (tollL (dP d)<=rowPrice d r u)%Z -> wideMarker d r u+2<=u/2 -> 0<wideMarker d r (m-1) ->
 shortKeep d r u (m-u).
Proof.
 intros Rp Rd J R2 Toll H0 Last.
 destruct (Rd J) as (V & Li & _ & Du & Line & Mk).
 pose proof (proj2 (first_iff d r u V Rp) Toll) as Fi.
 pose proof (forced_fit d r u Rp Fi) as Fo.
 split;[exists i;exact Li|]. split;[exact Du|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk|].
 refine (markers_from_last d r u (m-u) i V Li R2 Fo H0 _).
 intros _. replace (u+(m-u)-1) with (m-1) by lia. exact Last.
Qed.
Lemma shape_mod d r u : 9<=u ->
 lin3f68_rooms.fshape (returnFields d r u)=lin3f68_rooms.iterShape ((u-9) mod 4) (false,false).
Proof.
 intro U. rewrite lin3f68_rooms.return_shape. f_equal. unfold thirdLength,thirdDate.
 pose proof (Nat.div_mod (u-9) 4 ltac:(lia)). lia.
Qed.
