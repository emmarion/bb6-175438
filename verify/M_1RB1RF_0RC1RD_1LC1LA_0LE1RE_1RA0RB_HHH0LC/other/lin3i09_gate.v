From L3 Require lin3e221_blocks lin3e223_cycle lin3e227_relay lin3e699_bound lin3e699_guard lin3e699_space lin3e787_stop.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e223_place.upperP.
From L3 Require Import lin3e223_cycle lin3e699_guard lin3e699_bound.
Local Open Scope nat_scope.
Local Opaque lastTurn.
From L3 Require Import lin3e787_stop lin3e699_guard lin3e699_bound lin3e699_space lin3e227_relay lin3e223_cycle lin3e221_blocks.
Theorem gates_last k :
 let q:=lastTurn k in 7<=k -> gates k (20+8*q+8) (S (S (3+2*q))).
Proof.
 intros q K. destruct (turn_spec k K) as (L & _ & Ok). fold q in L,Ok.
 pose proof (mature_room k K) as F.
 destruct q as [|p] eqn:E;[lia|].
 pose proof (proj2 (gates_exact k p K ltac:(lia)) (Ok p ltac:(lia))) as G.
 replace (20+8*S p+8) with (20+8*(p+2)) by lia.
 replace (S (S (3+2*S p))) with (3+2*(p+2)) by lia. exact G.
Qed.
Theorem enables_two k :
 let q:=lastTurn k in 7<=k -> chooseStop k q=CrossTwo ->
 enables k (nextEight (20+8*q+8)) (twoExtra (S (S (3+2*q)))).
Proof.
 intros q K M. pose proof (stop_exact k q K eq_refl) as S0. rewrite M in S0.
 unfold stopSpec in S0. cbv zeta in S0. destruct S0 as [One _].
 unfold nextEight,twoExtra.
 replace (20+8*q+8+8) with (20+8*(q+2)) by lia.
 replace (S (S (S (S (3+2*q))))) with (3+2*(q+2)) by lia. exact One.
Qed.
