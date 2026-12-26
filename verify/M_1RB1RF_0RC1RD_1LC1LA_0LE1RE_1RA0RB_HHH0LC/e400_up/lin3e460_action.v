From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e374_dates lin3e334_value.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition chosen ka irr A Q :=
 let j:=nextEight (indexB irr A Q) in let d:=twoExtra (waitB irr A Q) in
 placed_at ka j d (nextEight j) (twoExtra d).
Local Opaque balanceAt.
