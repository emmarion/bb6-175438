From L3 Require lin3e550_first lin3e572_real lin3e573_guard lin3e577_embed lin3e578_four lin3e583_depth lin3e583_link lin3e596_link lin3e596_reserve lin3e597_cut lin3e597_link.
From Coq Require Import Arith Lia ZArith List NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e550_first lin3e572_real lin3e573_guard lin3e577_embed lin3e583_link lin3e583_depth lin3e596_link lin3e596_reserve lin3e578_four lin3e597_link lin3e597_cut.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP lin3e473_tower.height7.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e582_path.shortPath.
Local Open Scope nat_scope.
Local Opaque lin3e366_train.valueD lin3e366_train.sizeD.
Local Open Scope nat_scope.
Definition startRows k x y d :=
 match d with 0=>secondData k x | 1=>thirdData k x | _=>fourthData k y end.
Theorem first_links k x y I :
 7<=k -> firstPrice k x -> thirdLimit k x y -> nextHeight k+3<=I ->
 forall l,l<2 -> routeLink I (startRows k x y l) (startRows k x y (S l)).
Proof.
 intros K X Y A [|[|l]] L.
 - pose proof (proj2 (reserve_prices k)).
   exact (prior_link _ _ _ (include_link _ _ _ (regular_link k x I ltac:(lia) X ltac:(lia)))).
 - exact (prior_link _ _ _ (regular_third_link k x y I K X Y A)).
 - lia.
Qed.
