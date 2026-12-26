From L3 Require lin3e476_step.
From Coq Require Import List Arith ZArith NArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e476_step.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e93_sweep.p4 lin3e366_join.depthD lin3e371_drain.throughD lin3e373_return.jumpSize lin3e218_return.depth.
Lemma reserve_true q : q-17=reserve_at true q.
Proof. reflexivity. Qed.
Lemma reserve_false q : q-16=reserve_at false q.
Proof. reflexivity. Qed.
