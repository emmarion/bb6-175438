From L3 Require Import e25_to_e67_next e56_to_e84_odd.
From BusyCoq Require Import Individual62.
Import lin3e56_memo lin3e72_ind.
From Coq Require Import Arith.
Lemma lp3_eq : lp (seqL 2) = 3922%nat.
Proof.
  assert (S1 : forall n, lp (seqL (S n)) = (4 * lp (seqL n) + 10)%nat) by (intro n; cbn [seqL]; destruct (Nat.even n); reflexivity).
  rewrite !S1. vm_compute. reflexivity.
Qed.
