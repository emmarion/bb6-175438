From L3 Require Import e224_to_e483_uniform e227_to_e335_child e30_to_e40_chk.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e476_step lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Definition loaded ka v := (p4 (S (jump_at ka))<=Z.of_nat v)%Z.
