From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Lemma to_nat_add_small (a : N) (d : nat) : N.to_nat (a + N.of_nat d) = N.to_nat a + d.
Proof. rewrite N2Nat.inj_add, Nat2N.id. reflexivity. Qed.
