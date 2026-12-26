From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump.
From Coq Require Import List Arith Lia NArith ZArith.
Import ListNotations.
Definition psi (F : fam) (s : N) : Z := (3 * Z.of_N s - Z.of_nat (cellsFN F s))%Z.
