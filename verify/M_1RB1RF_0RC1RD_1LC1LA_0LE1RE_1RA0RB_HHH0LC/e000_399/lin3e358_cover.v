From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition level_price:=p4 (N.to_nat 16411559-15).
