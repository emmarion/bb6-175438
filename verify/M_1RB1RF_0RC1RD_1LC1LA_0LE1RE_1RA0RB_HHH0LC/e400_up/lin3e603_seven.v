From L3 Require lin3e221_loop lin3e366_join lin3e371_drain lin3e476_step lin3e502_close.
From Coq Require Import Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e476_step lin3e502_close lin3e371_drain lin3e366_join.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque throughD depthD jump_at lin3e93_sweep.p4.
Lemma fit_at n bare q e :
 2<=q -> e=reserve_at bare q ->
 throughD (level n) (depthD (level n))+3<=e ->
 jump_at (level n)+4<=e -> reserve_fits n bare q.
Proof. intros Q -> H J. exact (conj Q (conj H J)). Qed.
