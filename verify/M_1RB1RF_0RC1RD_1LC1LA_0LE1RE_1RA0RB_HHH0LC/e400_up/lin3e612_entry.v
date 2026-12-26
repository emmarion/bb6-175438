From L3 Require lin3e20_zone lin3e476_step lin3e514_deficit lin3e565_seed lin3e597_height.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e476_step lin3e597_height lin3e565_seed lin3e514_deficit lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque contactHeight lin3e584_plan.altitude.
Lemma room_child k bare q :
 contactHeight k+3<=reserve_at bare q -> 64<=q-2.
Proof.
 intro H. pose proof (proj1 (first_cost k)) as P.
 unfold thirdSize,upstairs,Pnx in P. unfold reserve_at in H. destruct bare;lia.
Qed.
