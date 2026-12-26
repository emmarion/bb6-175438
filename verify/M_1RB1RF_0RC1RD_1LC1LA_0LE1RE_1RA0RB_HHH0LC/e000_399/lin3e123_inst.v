From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e123_tg lin3e123_chk lin3e123_data.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma r5_fz r : fzOK (N.to_nat 31395) -> fzOK (N.to_nat 2009427) -> Forall fzI (r5_xs r).
Proof. intros H1 H2. unfold r5_xs. repeat (apply Forall_cons; [first [exact I | exact H1 | exact H2]|]). apply Forall_nil. Qed.
