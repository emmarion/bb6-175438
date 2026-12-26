From L3 Require lin3e437_six lin3e554_source lin3e566_law lin3e572_depth lin3e572_real lin3e572_step lin3e597_fund lin3e653_start.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e437_six lin3e554_source lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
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
Local Opaque lin3e137_cnt.cntA.
From L3 Require Import lin3e653_start lin3e437_six lin3e554_source.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
From L3 Require Import lin3e566_law lin3e572_real lin3e597_fund lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e653_find.limitAt.
From L3 Require Import lin3e566_law.
Local Open Scope nat_scope.
Lemma third_base k : 7<=k -> lin3e572_depth.base (lin3e572_real.thirdData k 0)=thirdValue k 0.
Proof.
 intro K. change (lin3e572_step.nextBase (secondD k) (initialUpper k)=thirdValue k 0).
 exact (lin3e597_fund.start_regular k (horizonX k) ltac:(lia) (lin3e653_start.computed_second k K)).
Qed.
