From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3r13_psi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma cells_round_le F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  (N.of_nat (cellsFN F s) <= 3 * k + N.of_nat (cellsFN F (s - k)))%N.
Proof.
  intros HF Hs Hk.
  rewrite <- (N2Nat.id s), <- (N2Nat.id k) in *. rewrite <- Nat2N.inj_sub, !cellsFN_eq.
  rewrite maxSN_eq in Hs.
  pose proof (usedF_eq F (N.to_nat s) (N.to_nat k) HF ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem psi_mono F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N -> (psi F (s - k) <= psi F s)%Z.
Proof.
  intros HF Hs Hk. pose proof (cells_round_le F s k HF Hs Hk) as H. unfold psi.
  rewrite N2Z.inj_sub by exact Hk. apply N2Z.inj_le in H. rewrite N2Z.inj_add, N2Z.inj_mul, nat_N_Z in H.
  rewrite nat_N_Z in H. lia.
Qed.
Theorem used_psi F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  Z.of_N (usedFN F s k) = (psi F s - psi F (s - k))%Z.
Proof.
  intros HF Hs Hk. pose proof (cells_round_le F s k HF Hs Hk) as H. unfold usedFN, psi.
  rewrite N2Z.inj_sub by exact H. rewrite N2Z.inj_add, N2Z.inj_mul, !nat_N_Z, N2Z.inj_sub by exact Hk. lia.
Qed.
