From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e34_tr.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition firstL (P:nat) (x:nat -> Z) : list Z :=
 removelast (lin3e34_tr.newL P (x 3) (lin3e34_tr.newL P (x 2) (removelast (lin3e34_tr.newL P (x 1) [x 0])))).
