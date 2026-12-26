From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint trn0 (fuel : nat) (X : list ps) (j : N) : option (list ps * list ps * N) :=
  match rndc false X with
  | (w1, false, true) => Some (X, w1, j)
  | (X', false, false) => match fuel with O => None | S f => trn0 f X' (j + 1) end
  | _ => None
  end.
