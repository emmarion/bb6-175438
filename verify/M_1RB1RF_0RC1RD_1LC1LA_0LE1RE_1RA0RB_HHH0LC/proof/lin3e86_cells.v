From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List.
Import ListNotations.
(* Only the case followed by an unbounded descent needs a
   separate prefix run. The finite entries are checked in lin3e86_obj. *)
Lemma c_oC : forall l r, l <* <[1;0] {{B}}> [1;0;1;1;1;1;1;1;1;0;0;0;0] *> r -[tm]->*
                         l {{C}}> [1;0;0;0;1;1;1;1;1;1;1;1;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
