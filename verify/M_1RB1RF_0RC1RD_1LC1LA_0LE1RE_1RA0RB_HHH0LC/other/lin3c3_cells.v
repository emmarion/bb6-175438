From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List.
Import ListNotations.
Lemma c_m1 : forall l r, l <* <[1;0] {{B}}> [1;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                         l {{C}}> [1;0;0;0;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m11_1 : forall l r, l {{B}}> [1;1;0;1;1;1;1;1;1] *> r -[tm]->* l {{C}}> [1;0;0;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m11_2 : forall l r, l {{B}}> [1;1;0;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                            l {{C}}> [1;0;0;0;0;0;0;0;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m11_3 : forall l r, l {{B}}> [1;1;0;0;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                            l {{C}}> [1;0;0;0;0;0;0;0;0;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m011_1 : forall l r, l {{B}}> [0;1;1;0;1;1;1;1;1;1] *> r -[tm]->* l {{C}}> [1;0;0;0;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m011_2 : forall l r, l {{B}}> [0;1;1;0;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                             l {{C}}> [1;0;0;0;0;0;0;0;0;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_m011_3 : forall l r, l {{B}}> [0;1;1;0;0;0;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                             l {{C}}> [1;0;0;0;0;0;0;0;0;0;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
