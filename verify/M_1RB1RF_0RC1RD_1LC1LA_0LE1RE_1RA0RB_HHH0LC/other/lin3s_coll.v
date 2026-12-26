From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Lemma j1_te_g0 : forall l r, l <* <[0;1;1;0] {{B}}> [1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[0;1;1;0;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_te_g1 : forall l r, l <* <[0;1;1;0] {{B}}> [0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[0;1;1;0;1;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_te_g2 : forall l r, l <* <[0;1;1;0] {{B}}> [0;0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[1;0;1;1;1;0;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_te_g3 : forall l r, l <* <[0;1;1;0] {{B}}> [0;0;0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[1;0;1;1;1;0;1;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_t1_g1 : forall l r, l <* <[0;1;1;0] {{B}}> [1;0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[0;1;1;0;0;1;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_t1_g3 : forall l r, l <* <[0;1;1;0] {{B}}> [1;0;0;0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[1;0;1;1;1;0;0;1;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_t11_g2 : forall l r, l <* <[0;1;1;0] {{B}}> [1;1;0;0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[0;1;1;0;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_t11_g3 : forall l r, l <* <[0;1;1;0] {{B}}> [1;1;0;0;0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[0;1;1;0;1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_t011_g2 : forall l r, l <* <[0;1;1;0] {{B}}> [0;1;1;0;0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[0;1;1;0;1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_t011_g3 : forall l r, l <* <[0;1;1;0] {{B}}> [0;1;1;0;0;0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[0;1;1;0;1;1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_t0011_g2 : forall l r, l <* <[0;1;1;0] {{B}}> [0;0;1;1;0;0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[1;0;1;1;1;0;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma j1_t0011_g3 : forall l r, l <* <[0;1;1;0] {{B}}> [0;0;1;1;0;0;0;1;1;1;1;1;1;1;0;1;1;1] *> r -[tm]->* l <* <[1;0;1;1;1;0;1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
