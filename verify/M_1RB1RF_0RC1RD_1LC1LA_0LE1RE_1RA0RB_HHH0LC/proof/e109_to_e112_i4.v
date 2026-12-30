(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e112_to_e216_room.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e112_i4.
Import lin3e112_cls.
Lemma q1 : qE 1 = 3923%nat.
Proof. reflexivity. Qed.
End lin3e112_i4.
