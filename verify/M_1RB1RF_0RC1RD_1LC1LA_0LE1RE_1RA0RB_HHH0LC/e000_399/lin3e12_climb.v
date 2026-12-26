From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition r0Z (P : nat) (s G : N) : Z := (Z.of_N G - Z.of_N (bOf (S P) s))%Z.
