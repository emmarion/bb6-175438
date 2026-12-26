From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Lemma certC_intro P0 PE rhod gbc (Yz : Z) k0 j k : PE = S P0 -> (2 <= P0)%nat -> (rhod < LpN PE)%N -> (4 <= gbc)%N ->
  psi (FE PE tE) rhod - Z.of_N gbc + (4 * Z.of_nat PE + 8) = Yz -> 0 <= Yz -> 2 * Yz <= 5 * 4 ^ Z.of_nat PE ->
  winC PE k0 j k (Z.to_N Yz mod 4 ^ N.of_nat (S j)) = true -> certC P0 rhod gbc k0 j k = true.
Proof.
  intros EPE HP Hr Hg EY HY0 HY5 HW. unfold certC. cbv zeta. rewrite <- EPE, EY.
  apply andb_true_intro; split; [apply andb_true_intro; split; [apply andb_true_intro; split; [apply andb_true_intro; split; [apply andb_true_intro; split|]|]|]|].
  - apply Z.leb_le. exact HY0.
  - apply Nat.leb_le. exact HP.
  - apply N.leb_le. lia.
  - apply N.leb_le. exact Hg.
  - apply N.leb_le. apply N2Z.inj_le. rewrite !N2Z.inj_mul, Z2N.id by exact HY0.
    rewrite N2Z.inj_pow, nat_N_Z. exact HY5.
  - exact HW.
Qed.
