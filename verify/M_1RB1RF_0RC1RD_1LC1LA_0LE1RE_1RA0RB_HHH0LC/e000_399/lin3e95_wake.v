From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Iw (p : nat) (Y : Z) (GKl : N) : Z := (4 * Y + 6 * Z.of_N GKl + 36 * Z.of_nat p + 118 - 2 * 4 ^ Z.of_nat (2 * p + 4))%Z.
