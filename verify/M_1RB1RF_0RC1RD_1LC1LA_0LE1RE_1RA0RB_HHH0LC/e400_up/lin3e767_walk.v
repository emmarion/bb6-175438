From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
Definition spentSlot P x g :=
 ([Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true)],@None N,
  Some (Z.to_N (Z.of_N g-4-MRof P x))).
