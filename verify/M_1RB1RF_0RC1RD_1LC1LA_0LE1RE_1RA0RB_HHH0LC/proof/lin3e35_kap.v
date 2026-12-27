From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3e9_inv lin3e9_inst.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition kapG (c : N) (n : nat) : N := cellsW (blkN n (LpN n - c)).
Lemma kap_kapG P : kap P = kapG 3 P.
Proof. reflexivity. Qed.
Lemma kapG_split t m c : 1 <= c -> c + N.of_nat m <= LpN t ->
  kapG c (m + t) = N.of_nat m + cellsW (blkN t (LpN t - (c + N.of_nat m))).
Proof. intros H1 H2. unfold kapG. rewrite (blk_tops t m c H1 H2). apply cellsW_repA. Qed.
Lemma blkN_D p rho : 1 <= rho -> rho <= LpN p -> blkN (S p) rho = pD :: blkN p (rho - 1).
Proof.
  intros H1 H2. cbn [blkN]. cbv zeta. destruct (N.eqb_spec rho 0); [lia|].
  destruct (N.leb_spec rho (LpN p)); [reflexivity|lia].
Qed.
Lemma blkN_C p rho : LpN p < rho -> rho <= 2 * LpN p -> blkN (S p) rho = pC :: blkN p (rho - LpN p - 1).
Proof.
  intros H1 H2. cbn [blkN]. cbv zeta. destruct (N.eqb_spec rho 0); [lia|].
  destruct (N.leb_spec rho (LpN p)); [lia|]. destruct (N.leb_spec rho (2 * LpN p)); [reflexivity|lia].
Qed.
Lemma blkN_B p rho : 2 * LpN p + 2 <= rho -> rho <= 3 * LpN p + 1 -> blkN (S p) rho = pB :: blkN p (rho - 2 * LpN p - 2).
Proof.
  intros H1 H2. cbn [blkN]. cbv zeta. destruct (N.eqb_spec rho 0); [lia|].
  destruct (N.leb_spec rho (LpN p)); [lia|]. destruct (N.leb_spec rho (2 * LpN p)); [lia|].
  destruct (N.eqb_spec rho (2 * LpN p + 1)); [lia|]. destruct (N.leb_spec rho (3 * LpN p + 1)); [reflexivity|lia].
Qed.
Lemma LpN_lin n : 4 * N.of_nat n + 1 <= LpN n.
Proof. induction n as [|n IH]; [cbn; lia|]. rewrite LpN_S. lia. Qed.
Lemma tail_step n j : N.of_nat n + j + 1 <= LpN n ->
  cellsW (blkN (S n) (N.of_nat (S n) + j)) = 1 + cellsW (blkN n (N.of_nat n + j)).
Proof.
  intro H. rewrite blkN_D by lia. cbn [cellsW ccl]. f_equal. f_equal. f_equal. lia.
Qed.
Lemma tail0 n : cellsW (blkN n (N.of_nat n + 0)) = N.of_nat n.
Proof.
  induction n as [|n IH]; [reflexivity|]. pose proof (LpN_lin n). rewrite tail_step by lia. rewrite IH. lia.
Qed.
Lemma tail1 n : (1 <= n)%nat -> cellsW (blkN n (N.of_nat n + 1)) = N.of_nat n - 1.
Proof.
  induction n as [|n IH]; [lia|]. intros _. destruct n as [|n]; [reflexivity|].
  pose proof (LpN_lin (S n)). rewrite tail_step by lia. rewrite IH by lia. lia.
Qed.
Lemma tail2 n : (1 <= n)%nat -> cellsW (blkN n (N.of_nat n + 2)) = N.of_nat n + 2.
Proof.
  induction n as [|n IH]; [lia|]. intros _. destruct n as [|n]; [reflexivity|].
  pose proof (LpN_lin (S n)). rewrite tail_step by lia. rewrite IH by lia. lia.
Qed.
Lemma tail3 n : (1 <= n)%nat -> cellsW (blkN n (N.of_nat n + 3)) = N.of_nat n + 1.
Proof.
  induction n as [|n IH]; [lia|]. intros _. destruct n as [|n]; [reflexivity|].
  pose proof (LpN_lin (S n)). rewrite tail_step by lia. rewrite IH by lia. lia.
Qed.
Lemma tail4 n : (2 <= n)%nat -> cellsW (blkN n (N.of_nat n + 4)) = N.of_nat n.
Proof.
  induction n as [|n IH]; [lia|]. intros Hn. destruct n as [|n]; [lia|]. destruct n as [|n]; [reflexivity|].
  pose proof (LpN_lin (S (S n))). rewrite tail_step by lia. rewrite IH by lia. lia.
Qed.
Lemma tail5 n : (2 <= n)%nat -> cellsW (blkN n (N.of_nat n + 5)) = N.of_nat n - 1.
Proof.
  induction n as [|n IH]; [lia|]. intros Hn. destruct n as [|n]; [lia|]. destruct n as [|n]; [reflexivity|].
  pose proof (LpN_lin (S (S n))). rewrite tail_step by lia. rewrite IH by lia. lia.
Qed.
Lemma tail6 n : (2 <= n)%nat -> cellsW (blkN n (N.of_nat n + 6)) = N.of_nat n - 2.
Proof.
  induction n as [|n IH]; [lia|]. intros Hn. destruct n as [|n]; [lia|]. destruct n as [|n]; [reflexivity|].
  pose proof (LpN_lin (S (S n))). rewrite tail_step by lia. rewrite IH by lia. lia.
Qed.
Lemma kapP_fam k c n j : (2 <= k)%nat -> 1 <= c -> c <= 3 -> j <= 4 -> N.of_nat n + c + j = 46 * LpN k + 15 ->
  kapG c n = N.of_nat n - N.of_nat k + cellsW (blkN k (N.of_nat k + j)).
Proof.
  intros Hk Hc1 Hc3 Hj E. pose proof (LpN_lin k) as Hl.
  replace n with ((n - (k + 3)) + S (S (S k)))%nat by lia.
  rewrite kapG_split by (try rewrite !LpN_S; lia).
  rewrite (blkN_C (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_D (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_B k) by (rewrite !LpN_S; lia).
  cbn [cellsW ccl]. rewrite !LpN_S.
  replace (64 * LpN k + 21) with (4 * (4 * (4 * LpN k + 1) + 1) + 1) by lia.
  match goal with |- context [blkN k ?r] => replace r with (N.of_nat k + j) by lia end.
  lia.
Qed.
Lemma kapB_fam k c n j : (2 <= k)%nat -> 1 <= c -> c <= 3 -> j <= 2 -> N.of_nat n + c + j = 23 * LpN k + 7 ->
  kapG c n = N.of_nat n - N.of_nat k + 1 + cellsW (blkN k (N.of_nat k + j)).
Proof.
  intros Hk Hc1 Hc3 Hj E. pose proof (LpN_lin k) as Hl.
  replace n with ((n - (k + 3)) + S (S (S k)))%nat by lia.
  rewrite kapG_split by (try rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_B (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_C k) by (rewrite !LpN_S; lia).
  cbn [cellsW ccl]. rewrite !LpN_S.
  match goal with |- context [blkN k ?r] => replace r with (N.of_nat k + j) by lia end.
  lia.
Qed.
Lemma kapE_fam k c n j : (2 <= k)%nat -> 1 <= c -> c <= 3 -> j <= 6 -> N.of_nat n + c + j = 92 * LpN k + 30 ->
  kapG c n = N.of_nat n - N.of_nat k + cellsW (blkN (S k) (N.of_nat (S k) + j)).
Proof.
  intros Hk Hc1 Hc3 Hj E. pose proof (LpN_lin k) as Hl.
  replace n with ((n - (k + 4)) + S (S (S (S k))))%nat by lia.
  rewrite kapG_split by (try rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S (S k)))) by (rewrite !LpN_S; lia).
  rewrite (blkN_B (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_C (S k)) by (rewrite !LpN_S; lia).
  cbn [cellsW ccl]. rewrite !LpN_S.
  match goal with |- context [blkN (S k) ?r] => replace r with (N.of_nat (S k) + j) by lia end.
  lia.
Qed.
Definition lK (ka : nat) : N := LpN (ka - 1).
Definition P0K (ka : nat) : nat := N.to_nat (23 * lK ka + 4).
Definition PbK (ka : nat) : nat := S (P0K ka).
Definition PK (ka : nat) : nat := (2 * P0K ka + 2)%nat.
Lemma lK_4 ka : (1 <= ka)%nat -> 3 * lK ka + 1 = 4 ^ N.of_nat ka.
Proof.
  intro H. unfold lK. replace ka with (S (ka - 1)) at 2 by lia. generalize (ka - 1)%nat. clear.
  induction n as [|n IH]; [reflexivity|]. rewrite LpN_S.
  replace (N.of_nat (S (S n))) with (N.succ (N.of_nat (S n))) by lia. rewrite N.pow_succ_r'. lia.
Qed.
Lemma P0K_5 : P0K 5 = 7847%nat. Proof. reflexivity. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let k := (ka - 1)%nat.
Let P0 := P0K ka.
Let P := PK ka.
Theorem kap_K : kap P = N.of_nat P + 2.
Proof.
  rewrite kap_kapG, (kapP_fam k 3 P 2) by (unfold P, PK, P0K, lK; fold k; lia).
  rewrite tail2 by (unfold k; lia). unfold P, PK, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap2_K : kapG 2 P = N.of_nat P + 1.
Proof.
  rewrite (kapP_fam k 2 P 3) by (unfold P, PK, P0K, lK; fold k; lia).
  rewrite tail3 by (unfold k; lia). unfold P, PK, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_K : kapG 1 P = N.of_nat P.
Proof.
  rewrite (kapP_fam k 1 P 4) by (unfold P, PK, P0K, lK; fold k; lia).
  rewrite tail4 by (unfold k; lia). unfold P, PK, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_qK : kapG 1 (S P) = N.of_nat P + 2.
Proof.
  rewrite (kapP_fam k 1 (S P) 3) by (unfold P, PK, P0K, lK; fold k; lia).
  rewrite tail3 by (unfold k; lia). unfold P, PK, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_P0K : kapG 1 P0 = N.of_nat P0 + 3.
Proof.
  rewrite (kapB_fam k 1 P0 2) by (unfold P0, P0K, lK; fold k; lia).
  rewrite tail2 by (unfold k; lia). unfold P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap3_P0K : kapG 3 P0 = N.of_nat P0 + 1.
Proof.
  rewrite (kapB_fam k 3 P0 0) by (unfold P0, P0K, lK; fold k; lia).
  rewrite tail0. unfold P0, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_PE1K : kapG 1 (2 * S P + 1) = N.of_nat (2 * S P + 1) - 1.
Proof.
  rewrite (kapE_fam k 1 (2 * S P + 1) 6) by (unfold P, PK, P0K, lK; fold k; lia).
  rewrite tail6 by (unfold k; lia). unfold P, PK, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
Theorem kap1_PEK : kapG 1 (2 * S P + 2) = N.of_nat (2 * S P + 2).
Proof.
  rewrite (kapE_fam k 1 (2 * S P + 2) 5) by (unfold P, PK, P0K, lK; fold k; lia).
  rewrite tail5 by (unfold k; lia). unfold P, PK, P0K, lK. fold k. pose proof (LpN_lin k). lia.
Qed.
End Kappa.
