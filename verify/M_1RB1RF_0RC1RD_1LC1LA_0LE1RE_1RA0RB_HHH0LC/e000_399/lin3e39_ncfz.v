From L3 Require lin3e15_ucls.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ucb3 : lin3e15_ucls.ucl := lin3e15_ucls.mkU 3 [pB] [pB; pB] 9 8.
