From L3 Require lin3e38_lvl lin3e41_fin lin3e41_tow lin3e565_tail lin3e566_law lin3e570_row lin3e572_depth lin3e572_real lin3e597_fund lin3e653_start lin3f34_rows.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e653_start lin3e565_tail lin3e570_row.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl lin3e653_start.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX lin3e93_sweep.vmk lin3e93_sweep.vend.
From L3 Require Import lin3e570_row lin3e566_law lin3e41_fin lin3e572_real lin3e653_start lin3e597_fund lin3f34_rows.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt rowPrice lin3e227_upper.tollL rowFund lin3e729_caller.returnFields.
Lemma third_money k : (4*dM (d4K k 0 0 0)<=4^Z.of_nat (dP (d4K k 0 0 0)))%Z.
Proof.
 change (4*((4^Z.of_nat (PL k 3)-(12*Z.of_nat (PL k 3)+16))/4)<=4^Z.of_nat (PL k 3))%Z.
 pose proof (Z.mul_div_le (4^Z.of_nat (PL k 3)-(12*Z.of_nat (PL k 3)+16)) 4 ltac:(lia)). lia.
Qed.
Lemma third_funded k i :
 7<=k -> i<horizonY k -> rowFund (d4K k 0 0 0) (thirdValue k 0) i.
Proof.
 intros K I. pose proof (computed_second k K) as X. pose proof (computed_third k K) as Y.
 pose proof (proj1 (proj2 Y)).
 exact (proj2 (fund_regular k _ _ i ltac:(lia) X Y ltac:(lia)) I).
Qed.
Lemma third_row_eq k :
 7<=k -> thirdRow k=rowOf (d4K k 0 0 0) (thirdValue k 0) (horizonY k) (thirdLength (horizonX k)).
Proof.
 intro K. unfold thirdRow,thirdData. cbn [lin3e572_depth.desc lin3e572_depth.base].
 rewrite (start_regular k _ ltac:(lia) (computed_second k K)). reflexivity.
Qed.
