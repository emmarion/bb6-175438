From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e259_block lin3e334_value.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition emitted ka A Q :=
 placed_at ka (nextEight (indexAt A Q)) (twoExtra (waitingAt A Q))
 (indexAt A (Q+2)) (waitingAt A (Q+2)).
Local Opaque balanceAt.
