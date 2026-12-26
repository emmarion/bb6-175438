From BusyCoq Require Import Individual62.
From L3 Require Import lin3e9_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma to_N_mod Y h : 0 <= Y -> (Z.to_N Y mod 4 ^ N.of_nat (S h))%N = Z.to_N (Y mod mZ h).
Proof.
  intro HY. unfold mZ. rewrite Z2N.inj_mod by (try apply Z.pow_pos_nonneg; lia). f_equal.
  rewrite Z2N.inj_pow by lia. rewrite <- (nat_N_Z (S h)), N2Z.id. reflexivity.
Qed.
