(* The mass (l-1)x+k of a price x, the growth of the factor l from one row to the next, and the factor of one turn of the root. *)
From Coq Require Import List ZArith Lia.
Local Open Scope Z_scope.
Definition vL (lam kap r : Z) : Z := (lam - 1) * r + kap.
Definition muL (lam : Z) : Z := 4 * lam - 3.
Definition lamNext (lam : Z) : Z := (lam * muL lam) ^ 2.
Definition lam2 : Z := 68317413376.
Lemma lamNext_ge lam : 50 <= lam -> 50 <= lamNext lam.
Proof. intro H. unfold lamNext, muL. nia. Qed.
