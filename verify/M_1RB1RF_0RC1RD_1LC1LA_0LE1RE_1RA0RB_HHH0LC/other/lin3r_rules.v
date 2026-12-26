From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List.
Import ListNotations.
Definition tm := Eval compute in (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Lemma c_hole : forall l r, l <* <[0] {{C}}> [1;0] *> r -[tm]->* l <* <[1;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_sw0 : forall l r, l {{B}}> [1;1;1] *> r -[tm]->* l <* <[1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_sw1 : forall l r, l {{B}}> [0;1;1;1] *> r -[tm]->* l <* <[1;1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_turn : forall l r, l <* <[1;1;1;0] {{B}}> [0;0] *> r -[tm]->* l {{C}}> [1;0;0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_desc : forall l r, l <* <[1] {{C}}> [1;0] *> r -[tm]->* l {{C}}> [1;0;0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_merge : forall l r, l <* <[0;1;1;0] {{B}}> [0;0] *> r -[tm]->* l <* <[1;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_gadget : forall l r, l <* <[0;0] {{C}}> [1;0;0;0;1;1;1] *> r -[tm]->* l <* <[1;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
