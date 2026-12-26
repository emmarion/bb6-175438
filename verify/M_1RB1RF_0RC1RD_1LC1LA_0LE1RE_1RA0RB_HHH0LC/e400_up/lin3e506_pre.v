From L3 Require lin3e506_move.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e506_move.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Definition lowGate ka Q := stripeGate ka (20+8*Q+8) (S (S (3+2*Q))).
