From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e628_ratio lin3e626_kind lin3e624_band lin3e605_dispatch lin3e605_split lin3e584_plan lin3e292_room.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem size_start k one j gd rho :
 inRange k one j gd ->
 stableSize (nextKind (Swept one) rho) (nextSize (Swept one) j (altitude k 1) rho) (nextChild k).
Proof.
 intro A. destruct (rear_band k one j gd A) as (T & M & L & U).
 destruct A as (_ & _ & Min & _).
 unfold stableSize,nextKind,nextSize. unfold separation,rearWidth in *.
 destruct (Nat.eqb rho (if one then 0 else 1));[cbn [slack];split;[trivial|lia]|].
 destruct one;cbn [farSize slack] in *;split;try trivial;try lia.
 destruct (Nat.eqb rho 1);lia.
Qed.
