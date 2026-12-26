From L3 Require lin3e38_lvl lin3e39_inst lin3e550_first lin3e566_weight lin3e573_order lin3e584_cash lin3e584_plan lin3e584_row lin3e586_orbit lin3e597_cut lin3e616_small lin3e622_link lin3e641_early lin3e641_rate lin3e641_shift.
From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e39_inst lin3e38_lvl lin3e566_weight.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e302_pure.factor lin3e27_geo.lamNext lamT kapT lin3e305_room.row_scale.
From L3 Require Import lin3e586_orbit.
Local Open Scope Z_scope.
Local Opaque lin3e549_second.basePrice lin3e547_product.startMass lam3 childWeight lin3e566_law.thirdBase.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e641_rate lin3e573_order lin3e584_row.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque capital lin3e634_seed.next_input lin3e570_row.rowPrice childWeight.
From L3 Require Import lin3e641_shift lin3e597_cut lin3e550_first lin3e641_early lin3e622_link lin3e616_small lin3e584_plan lin3e584_cash.
Local Open Scope nat_scope.
Local Opaque amount profile capital.
Lemma fourth_credit k a : k=a+7 ->
 rowCredit k 3 (profile k 0) (amount k 0) (S a).
Proof.
 intro E. destruct (first_price k ltac:(lia)) as (x & X & _).
 destruct (regular_limit k x ltac:(lia) X) as (y & Y & _).
 pose proof (proj2 (proj2 (proj2 (start_link k x y ltac:(lia) X Y)))) as G.
 change (totalR (firstAccount k)=capital (profile k 0) (amount k 0)) in G.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 rewrite <-G. exact (covers_regular k 2 _ _ (third_credit k a E)).
Qed.
Lemma fifth_credit k a : k=a+7 ->
 rowCredit k 4 (profile k 1) (amount k 1) a.
Proof.
 intro E. pose proof (fourth_credit k a E) as (_ & _ & _ & H).
 pose proof (proj1 (first_three k ltac:(lia))) as L.
 pose proof (route_cash _ _ _ L ltac:(change (1<=3);lia)) as T.
 change (capital (profile k 1) (amount k 1)=
  childWeight (PL k 4) (lamT 3) (capital (profile k 0) (amount k 0))) in T.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 rewrite T. exact (covers_regular k 3 _ _ H).
Qed.
