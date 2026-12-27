From L3 Require Import e56_to_e57_ev e72_to_e76_stop.
From BusyCoq Require Import Individual62.
Import lin3e56_memo lin3e72_ind.
From Coq Require Import Arith.
Lemma lp3_eq : lp (seqL 2) = 3922%nat.
Proof.
  assert (S1 : forall n, lp (seqL (S n)) = (4 * lp (seqL n) + 10)%nat) by (intro n; cbn [seqL]; destruct (Nat.even n); reflexivity).
  rewrite !S1. vm_compute. reflexivity.
Qed.
Lemma lp4_eq : lp (seqL 3) = 15698%nat.
Proof.
  assert (S1 : forall n, lp (seqL (S n)) = (4 * lp (seqL n) + 10)%nat) by (intro n; cbn [seqL]; destruct (Nat.even n); reflexivity).
  rewrite !S1. vm_compute. reflexivity.
Qed.
