From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_chk lin3e27_law.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Lemma U16'_fast P : U16' P = U16c (2 * P + 3) 4.
Proof. unfold U16'. rewrite U16c_eq. reflexivity. Qed.
