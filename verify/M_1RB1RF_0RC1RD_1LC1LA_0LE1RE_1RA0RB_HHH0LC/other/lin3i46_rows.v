From L3 Require lin3e38_lvl lin3e39_inst lin3e566_weight lin3e586_orbit lin3e685_cost.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e573_order.valueAt.
From L3 Require Import lin3e39_inst.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e573_order.valueAt.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e137_cnt.cntA.
From L3 Require Import lin3e38_lvl.
Local Open Scope nat_scope.
Local Opaque lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund.
From L3 Require Import lin3e685_cost lin3e586_orbit lin3e38_lvl lin3e566_weight.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma account_step k z : (7<=k)%nat -> (S z+6<=k)%nat ->
 totalR (accountAt k (S z))=childWeight (PL k (S (S (S (S z))))) (lamT (S (S (S z)))) (totalR (accountAt k z)).
Proof.
 intros K Zk. pose proof (all_prices k z (k-6-z) K ltac:(lia)) as (P & L & _).
 replace (z+3)%nat with (S (S (S z))) in * by lia.
 change (accountAt k (S z)) with (advanceRow (accountAt k z)).
 unfold advanceRow. cbn [totalR]. rewrite P,L. reflexivity.
Qed.
Local Opaque lamT kapT lin3e227_upper.tollL.
Local Open Scope nat_scope.
