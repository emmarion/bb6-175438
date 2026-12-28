From L3 Require Import e221_to_e308_gate e225_to_e226_exit e37_to_e127_toti.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e476_step lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition loaded ka v := (p4 (S (jump_at ka))<=Z.of_nat v)%Z.
