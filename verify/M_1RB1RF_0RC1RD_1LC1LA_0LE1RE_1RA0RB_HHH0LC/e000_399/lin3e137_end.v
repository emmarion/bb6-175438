From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e109_num.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_ind lin3e36_resK lin3e72_join lin3e96_ind.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fitsL m : fitsK (S m + 2) (nnL m) /\ (4 <= nnL m)%nat.
Proof.
  pose proof (memo_seq_closed m) as HR. unfold nnL. destruct (Nat.even m) eqn:E.
  - assert (Ho : Nat.odd (S m) = true) by (rewrite Nat.odd_succ; exact E).
    pose proof (lin3e109_num.ro_basic (S m) (seqL m) ltac:(lia) Ho HR) as B. cbv zeta in B.
    destruct B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H4 & HF & _). split; [exact HF|exact H4].
  - assert (He : Nat.even (S m) = true) by (rewrite Nat.even_succ; unfold Nat.odd; rewrite E; reflexivity).
    assert (Hm : (2 <= S m)%nat) by (destruct m; [discriminate E|lia]).
    pose proof (lin3e109_num.re_basic (S m) (seqL m) Hm He HR) as B. cbv zeta in B.
    destruct B as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H4 & HF & _). split; [exact HF|exact H4].
Qed.
