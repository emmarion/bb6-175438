From L3 Require lin3e273_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_gate lin3e558_action lin3e577_tick.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wideAt P r a p z b e w :=
 actionAt P r a p z b e w \/ (a=b /\ p=e /\ goesUp P r z w).
Lemma widen d x g gf : enough d x g gf -> carries d x g gf.
Proof.
 intros ((B & A & W) & C). split;[|exact C].
 split;[exact B|]. split;[exact A|]. unfold lin3e273_merge.gate. rewrite W. reflexivity.
Qed.
