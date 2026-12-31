From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3s7_blk lin3e9_inv.
Import lin3k_phi lin3s7_blk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Local Open Scope N_scope.
Notation p4 k := (4 ^ N.of_nat k).
Lemma p4_add a b : p4 (a + b) = p4 a * p4 b.
Proof. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. Qed.
Lemma p4_NZ p : Z.of_N (p4 p)=(4^Z.of_nat p)%Z.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma Tv_repD t : Tv (repeat pD t) = 0.
Proof. induction t as [|t IH]; [reflexivity|]. cbn [repeat Tv tdg]. rewrite IH. lia. Qed.
Lemma p4_mono a b : (a <= b)%nat -> p4 a <= p4 b.
Proof. intro H. apply N.pow_le_mono_r; lia. Qed.
