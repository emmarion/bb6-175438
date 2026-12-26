From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Lemma Lp_S p : Lp (S p) = 4 * Lp p + 1.
Proof. reflexivity. Qed.
Local Open Scope N_scope.
