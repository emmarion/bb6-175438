From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e34_tr lin3e17_law.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e38_sz lin3e42_fast.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma E2n n : (2 <= n)%nat -> 4 * 4 ^ Z.of_nat (2 * S n - 3) = 4 ^ Z.of_nat n * 4 ^ Z.of_nat n.
Proof.
  intro Hn. rewrite <- Z.pow_add_r by lia. replace (4 * 4 ^ Z.of_nat (2 * S n - 3)) with (4 ^ 1 * 4 ^ Z.of_nat (2 * S n - 3)) by lia.
  rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma E16n n : 16 ^ Z.of_nat (S n) = 16 * (4 ^ Z.of_nat n * 4 ^ Z.of_nat n).
Proof. change 16 with (4 * 4) at 1. rewrite Z.pow_mul_l. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r by lia. ring. Qed.
Theorem pos_room n M g : RegA n -> 4 * M <= 4 ^ Z.of_nat n -> 1024 * (4 ^ Z.of_nat n * 4 ^ Z.of_nat n) <= Z.of_N g -> MRof n M + 4 <= Z.of_N g.
Proof.
  intros HA HM Hg. rewrite <- (MRf_eq n HA). unfold MRf, PEf, psiE0f, KRf, Cwf, Lz. rewrite cKf_eq.
  pose proof (proj1 HA) as HR. pose proof (proj1 HR) as Hn.
  pose proof (lin3e17_law.cK_closed n) as EC. rewrite E16n in EC.
  pose proof (E2n n ltac:(lia)) as E2. pose proof (L_A n HR) as EL. pose proof (n_A n HR) as HnA. pose proof (A_big n HR) as HAb.
  rewrite !Nat2Z.inj_succ in *. rewrite !Z.pow_succ_r in EC by lia.
  assert (HN : 0 <= Z.of_nat n) by lia.
  replace (Z.of_nat (2 * S n + 2)) with (2 * Z.of_nat n + 4) by lia.
  revert EC E2 EL HnA HAb HM Hg HN.
  generalize (4 ^ Z.of_nat (2 * S n - 3)), (lin3e17_law.cK n), (4 ^ Z.of_nat n), (Z.of_N (LpN n)), (Z.of_N g). generalize (Z.of_nat n). clear.
  intros N E c A L G EC E2 EL HnA HAb HM Hg HN.
  assert (HA0 : 0 <= A) by lia.
  assert (HAL : 3 * (A * L) = 4 * (A * A) - A).
  { replace (3 * (A * L)) with (A * (3 * L)) by ring. rewrite EL. ring. }
  assert (HAN : 12 * (A * N) + 4 * A <= 4 * (A * A)).
  { pose proof (Z.mul_le_mono_nonneg_l (12 * N + 4) (4 * A) A HA0 HnA) as H. replace (A * (12 * N + 4)) with (12 * (A * N) + 4 * A) in H by ring.
    replace (A * (4 * A)) with (4 * (A * A)) in H by ring. exact H. }
  assert (HAN0 : 0 <= A * N) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HAM : 4 * (A * M) <= A * A).
  { pose proof (Z.mul_le_mono_nonneg_l (4 * M) A A HA0 HM) as H. replace (A * (4 * M)) with (4 * (A * M)) in H by ring. exact H. }
  replace (128 * A * M) with (128 * (A * M)) by ring.
  replace (A * (24 * L - 9 * N - 4 + (-12 * L - 3 * N - 16))) with (12 * (A * L) - 12 * (A * N) - 20 * A) by ring.
  revert EC E2 HAL HAN HAN0 HAM Hg HAb. generalize (A * A), (A * L), (A * N), (A * M). intros AA AL AN AM EC E2 HAL HAN HAN0 HAM Hg HAb. lia.
Qed.
