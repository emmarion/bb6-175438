From Coq Require Import List ZArith Lia.
Import ListNotations.
Local Open Scope Z_scope.
Definition vL (lam kap r : Z) : Z := (lam - 1) * r + kap.
Definition muL (lam : Z) : Z := 4 * lam - 3.
Section Lam.
Variable lam : Z.
Hypothesis Hlam : 2 <= lam.
Lemma vL_mono' kap a b : a <= b -> vL lam kap a <= vL lam kap b.
Proof. unfold vL. intro H. assert ((lam - 1) * a <= (lam - 1) * b) by (apply Z.mul_le_mono_nonneg_l; lia). lia. Qed.
Lemma vL_aff kap r r' : r' = lam * r + kap <-> vL lam kap r' = lam * vL lam kap r.
Proof.
  unfold vL. split; intro H; [subst r'; ring|].
  assert (E : (lam - 1) * r' = (lam - 1) * (lam * r + kap)) by (rewrite Z.mul_add_distr_l; lia).
  apply Z.mul_reg_l in E; lia.
Qed.
End Lam.
Definition lamNext (lam : Z) : Z := (lam * muL lam) ^ 2.
Definition lam2 : Z := 68317413376.
Lemma lamNext_ge lam : 2 <= lam -> 2 <= lamNext lam.
Proof. intro H. unfold lamNext, muL. nia. Qed.
