From BusyCoq Require BB62.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith.
Import ListNotations.
Definition Dpat (c : Q * tape) : Prop :=
  exists l r, c = (D, (l, S1, Cons S0 (Cons S1 (Cons S0 r)))).
Lemma Dpat_halts : forall l r,
  halts_in tm (D, (l, S1, Cons S0 (Cons S1 (Cons S0 r)))) 3.
Proof.
  intros l r. eexists. split.
  - eapply multistep_S; [eapply step_right; reflexivity|]. cbn.
    eapply multistep_S; [eapply step_right; reflexivity|]. cbn.
    eapply multistep_S; [eapply step_right; reflexivity|]. cbn.
    apply multistep_0.
  - reflexivity.
Qed.
