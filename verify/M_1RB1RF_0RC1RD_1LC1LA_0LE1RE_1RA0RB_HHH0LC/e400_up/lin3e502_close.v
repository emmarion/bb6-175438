From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e476_step lin3e371_drain lin3e366_join lin3e221_loop.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition reserve_fits m bare q :=
 2<=q /\ throughD (level m) (depthD (level m))+3<=reserve_at bare q /\
 jump_at (level m)+4<=reserve_at bare q.
