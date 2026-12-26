From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import String List.
Import ListNotations.
Lemma c_turn1 : forall l r, l <* <[1;1;1;0] {{B}}> [1;0;0] *> r -[tm]->* l {{C}}> [1;0;0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_merge1 : forall l r, l <* <[0;1;1;0] {{B}}> [1;0;0] *> r -[tm]->* l <* <[1;0] {{B}}> [0;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_end11 : forall l r, l {{B}}> [1;1;0;0;0;0] *> r -[tm]->* l {{C}}> [1;0;0;0;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_end011 : forall l r, l {{B}}> [0;1;1;0;0;0;0] *> r -[tm]->* l {{C}}> [1;0;0;0;0;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
