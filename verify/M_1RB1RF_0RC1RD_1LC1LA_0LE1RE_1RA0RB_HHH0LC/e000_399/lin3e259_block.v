From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pairsAt A Q := 8*A+4*Q.
Definition indexAt A Q := 2*pairsAt A Q-15.
Definition waitingAt A Q := 4*A+2*Q-6.
Definition currentR ka A Q := balanceAt ka (indexAt A Q) (waitingAt A Q).
Local Opaque balanceAt.
