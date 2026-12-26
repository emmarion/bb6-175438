From L3 Require lin3e20_zone lin3e258_forecast lin3e34_tr lin3e41_tow lin3e525_tick lin3e661_stack lin3h40_route.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e525_tick.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h40_route.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Open Scope nat_scope.
Lemma pay_one d1 r1 rs1 g1 gf1 (z:list lev) x :
 lin3h40_route.fullRoute d1 r1 rs1 g1 gf1 ->
 lin3e258_forecast.forecast d1 r1 (length rs1,lin3e525_tick.sixGap (dP d1),Some g1,Some gf1)=x ->
 lin3e661_stack.repaid 1 (dP d1) r1
  (lv (dP d1) (rs1,lin3e525_tick.sixGap (dP d1),Some g1,Some gf1)::z) (Pnx (dP d1)) x z
  [lv (dP d1) (lin3e525_tick.afterCarry (dP d1) r1 rs1 g1)].
Proof.
 intros A E. subst x. pose proof (lin3h40_route.route_ready _ _ _ _ _ A) as H1.
 refine (lin3e661_stack.row_back 0 d1 r1 rs1 _ g1 gf1 _ _ _ _ _ H1 _).
 rewrite (proj2 (proj2 (proj1 H1))). exact (lin3e661_stack.bottom _ _ _).
Qed.
