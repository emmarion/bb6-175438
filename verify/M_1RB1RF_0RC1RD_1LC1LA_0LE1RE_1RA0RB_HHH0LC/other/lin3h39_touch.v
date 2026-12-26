From L3 Require lin3e257_budget lin3e258_forecast lin3e41_tow lin3e525_tick lin3h36_gate.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e525_tick.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h36_gate.
Local Open Scope nat_scope.
Lemma forecast_furtherG d r rs G g gf : fullGate d r rs g gf ->
 lin3e258_forecast.forecast d r (lin3e257_budget.brief (rs,G,Some g,Some gf))=further (dP d) (lastPaid (dP d) r rs) g gf.
Proof.
 intros (S0 & _). rewrite (proj2 (proj2 S0)). reflexivity.
Qed.
