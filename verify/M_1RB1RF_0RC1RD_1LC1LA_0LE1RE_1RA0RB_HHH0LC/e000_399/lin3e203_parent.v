From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e201_law lin3e203_ret.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sizeV t := 7*t+17.
Definition roomV t g := (power (sizeV t)<=Z.of_nat (g-needed t))%Z.
