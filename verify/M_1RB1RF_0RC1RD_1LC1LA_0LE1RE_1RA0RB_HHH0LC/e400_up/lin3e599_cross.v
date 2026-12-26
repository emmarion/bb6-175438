From L3 Require lin3e203_ret lin3e216_room lin3e532_budget lin3e93_sweep.
From Coq Require Import Arith Lia ZArith List NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP lin3e473_tower.height7.
From L3 Require Import lin3e203_ret lin3e532_budget lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma cross_budget I p f :
 p+3<=I -> creditAt I p f -> (power p<=Z.of_nat f)%Z.
Proof.
 intros A H. pose proof (compare_p4 _ _ A). unfold creditAt,power in *.
 rewrite <-!p4_eq in *. lia.
Qed.
