From L3 Require lin3e565_tail lin3e584_plan lin3e584_row lin3e653_find lin3e764_clock lin3e765_back.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA lin3e653_start.horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Import ListNotations.
From L3 Require Import lin3e584_row.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e764_clock lin3e765_back lin3e653_find lin3e565_tail.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund limitAt lin3e653_site.fourthAge.
Local Open Scope nat_scope.
Lemma index_step k j :
 indexAge k (S j)=thirdLength (limitAt (lin3e584_row.profile k (S j)) (lin3e584_plan.amount k (S j)) (indexAge k j)).
Proof. unfold indexAge. cbn [ordinary]. destruct (ordinary k j) as [m s]. reflexivity. Qed.
