(* The register sizes P0K and PK of a level and the digit counts of the words of these sizes. *)
From BusyCoq Require Import Individual62.
From L3 Require row_gaps.
From L3 Require Import register_round register_jump word_block word_top register_size.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Local Open Scope N_scope.
Export word_block(kapG).
Lemma kapG_split t m c : c + N.of_nat m <= LpN t ->
  kapG c (m + t) = N.of_nat m + cellsW (blkN t (LpN t - (c + N.of_nat m))).
Proof. intros H2. unfold kapG. rewrite (blk_top m t c H2). apply cellsW_repA. Qed.
Lemma LpN_lin n : 4 * N.of_nat n + 1 <= LpN n.
Proof. induction n as [|n IH]; [cbn; lia|]. rewrite LpN_S. lia. Qed.
(* THE CELLS OF AN INDEX WORD. The word of n letters at the index n + b has n + e cells, and e depends on b alone: a letter pD in front changes
   nothing, pC takes one cell and moves b by LpN n, pB adds one and moves b by 2 LpN n + 1. *)
Definition count n (b e : Z) := exists s, (Z.of_N s = Z.of_nat n + b)%Z /\ s < LpN n /\
  (Z.of_N (cellsW (blkN n s)) = Z.of_nat n + e)%Z.
Ltac place := rewrite ?LpN_eq in *; cbn [letterAt Lp ccl]; lia.
Lemma count_S x n b e b' e' : In x [pD; pC; pB] -> count n b e -> (b' = Z.of_nat (letterAt (Lp n) x) - Z.of_nat (Lp n) - 1 + b)%Z -> (e' = e + Z.of_N (ccl x) - 1)%Z ->
  count (S n) b' e'.
Proof.
  intros X (s & B & R & C) -> ->. exists (N.of_nat (letterAt (Lp n) x) - LpN n + s).
  assert (W : blkN (S n) (N.of_nat (letterAt (Lp n) x) - LpN n + s) = x :: blkN n s).
  { cbn [blkN]. cbv zeta. rewrite LpN_eq in *. destruct X as [<-|[<-|[<-|[]]]]; cbn [letterAt]; ncases; do 2 f_equal; lia. }
  rewrite W, LpN_S. rewrite LpN_eq in *. assert (Lp n <= letterAt (Lp n) x)%nat by (destruct X as [<-|[<-|[<-|[]]]]; cbn [letterAt]; lia). cbn [cellsW]. split; [lia|]. split; [destruct X as [<-|[<-|[<-|[]]]]; place|lia].
Qed.
Lemma count_pad n m b e : (n <= m)%nat -> count n b e -> count m b e.
Proof.
  intros H C. induction H as [|m H IH]; [exact C|]. apply (count_S pD _ _ _ _ _ (or_introl eq_refl) IH); place.
Qed.
(* ONE LAW FOR THE SIZES OF A LEVEL. Near a size n, for the words of m letters that lie c below their last index with n < m + c <= n + 3, the cells
   kapG c m depend on 2m + c alone: they are 2m + c - n - j. The number j is 1 at the size of a row and 2 at the size of its child. *)
Definition steady (n : nat) (j : N) := forall m c, 1 <= c <= 3 -> N.of_nat n < N.of_nat m + c <= N.of_nat n + 3 ->
  kapG c m + N.of_nat n + j = 2 * N.of_nat m + c.
(* The same for three indices in a row: each step up takes one cell. *)
Definition counts n b e := forall d, d <= 2 -> count n (b + Z.of_N d) (e - Z.of_N d).
Lemma count_mid n : (1 <= n)%nat -> counts n (-1) 1.
Proof.
  intros N d D. apply (count_pad 1 n _ _ N). exists d. split; [lia|]. split; [change (LpN 1) with 5; lia|].
  assert (d = 0 \/ d = 1 \/ d = 2) as [->|[->| ->]] by lia; reflexivity.
Qed.
Lemma steady_top t n b e j : (t + 2 <= n)%nat -> counts t b e -> (Z.of_nat n + 3 + b = Z.of_N (LpN t))%Z -> (e + Z.of_N j = 3)%Z -> steady n j.
Proof.
  intros T C E J m c Hc R. destruct (C (N.of_nat n + 3 - (N.of_nat m + c)) ltac:(lia)) as (s & B & Rs & Cs).
  assert (W : blkN m (LpN m - c) = repeat pA (m - t) ++ blkN t s).
  { replace m with ((m - t) + t)%nat at 1 2 by lia. rewrite blk_top by lia. do 2 f_equal. lia. }
  unfold kapG. rewrite W, cellsW_repA. lia.
Qed.
(* The sizes of the levels lie near 46 LpN k and 23 LpN k: behind their letters pA stand pC pD pB or pB pB pC. *)
Lemma steady_CDB k n b e j : counts k b e -> (Z.of_nat n + b = 46 * Z.of_N (LpN k) + 12)%Z -> (b <= Z.of_N (LpN k))%Z -> (e + Z.of_N j = 3)%Z -> steady n j.
Proof.
  intros C E B J. pose proof (LpN_lin k). apply (steady_top (S (S (S k))) n (18 * Z.of_N (LpN k) + 6 + b) e); [lia| |rewrite !LpN_S; lia|exact J]. intros d D.
  apply (count_S pC _ (2 * Z.of_N (LpN k) + 1 + b + Z.of_N d) (e - Z.of_N d + 1)); [cbn; auto| |place|cbn [ccl]; lia].
  apply (count_S pD _ (2 * Z.of_N (LpN k) + 1 + b + Z.of_N d) (e - Z.of_N d + 1)); [cbn; auto| |place|cbn [ccl]; lia].
  apply (count_S pB _ _ _ _ _ ltac:(cbn; auto) (C d D)); [place|cbn [ccl]; lia].
Qed.
Lemma steady_BBC k n b e j : counts k b e -> (Z.of_nat n + b = 23 * Z.of_N (LpN k) + 4)%Z -> (b <= Z.of_N (LpN k))%Z -> (e + Z.of_N j = 2)%Z -> steady n j.
Proof.
  intros C E B J. pose proof (LpN_lin k). apply (steady_top (S (S (S k))) n (41 * Z.of_N (LpN k) + 14 + b) (e + 1)); [lia| |rewrite !LpN_S; lia|lia]. intros d D.
  apply (count_S pB _ (9 * Z.of_N (LpN k) + 3 + b + Z.of_N d) (e - Z.of_N d)); [cbn; auto| |place|cbn [ccl]; lia].
  apply (count_S pB _ (Z.of_N (LpN k) + b + Z.of_N d) (e - Z.of_N d - 1)); [cbn; auto| |place|cbn [ccl]; lia].
  apply (count_S pC _ _ _ _ _ ltac:(cbn; auto) (C d D)); [place|cbn [ccl]; lia].
Qed.
(* A row, its child, and the two at the center, where only three low blocks occur. *)
Lemma steady_regular k i n : (S (S i) <= k)%nat -> N.of_nat n + 2 * LpN i = 46 * LpN k + 12 -> steady n 1.
Proof.
  intros K E. pose proof (LpN_mono i k ltac:(lia)). pose proof (LpN_mono (S i) k ltac:(lia)) as L. rewrite LpN_S in L.
  apply (steady_CDB k n (2 * Z.of_N (LpN i)) 2); [|lia..]. intros d D. apply (count_pad (S (S i)) k _ _ K). destruct i as [|i].
  - exists (4 + d). change (LpN 0) with 1. change (LpN 2) with 21. split; [lia|]. split; [lia|].
    assert (d = 0 \/ d = 1 \/ d = 2) as [->|[->| ->]] by lia; reflexivity.
  - apply (count_pad (S (S i)) (S (S (S i))) _ _ ltac:(lia)), (count_S pB _ _ _ _ _ ltac:(cbn; auto) (count_mid (S i) ltac:(lia) d D)); place.
Qed.
Lemma steady_child k i n : (S (S i) <= k)%nat -> N.of_nat n + 4 * LpN i = 92 * LpN k + 27 -> steady n 2.
Proof.
  intros K E. pose proof (LpN_mono i k ltac:(lia)). apply (steady_BBC (S k) n (4 * Z.of_N (LpN i)) 0); [|rewrite ?LpN_S; lia..]. intros d D.
  apply (count_pad (S (S i)) (S k) _ _ ltac:(lia)), (count_S pC _ _ _ _ _ ltac:(cbn; auto) (count_mid (S i) ltac:(lia) d D)); place.
Qed.
Lemma steady_P k n : (1 <= k)%nat -> N.of_nat n = 46 * LpN k + 13 -> steady n 2.
Proof. intros K E. apply (steady_CDB k n _ _ _ (count_mid k K)); lia. Qed.
Lemma steady_B k n : (1 <= k)%nat -> N.of_nat n = 23 * LpN k + 5 -> steady n 1.
Proof. intros K E. apply (steady_BBC k n _ _ _ (count_mid k K)); lia. Qed.
Definition lK (ka : nat) : N := LpN (ka - 1).
Lemma lK_lin ka : 4 * N.of_nat ka <= lK ka + 3.
Proof. unfold lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Definition P0K (ka : nat) : nat := N.to_nat (23 * lK ka + 4).
Definition PbK (ka : nat) : nat := S (P0K ka).
(* The last gap of the list: the last one that fits in front of the register. *)
Definition listEnd (ka : nat) : nat := (P0K ka - 2*ka - 7)/4.
Definition PK (ka : nat) : nat := (2 * P0K ka + 2)%nat.
(* The sizes of a level over Z. *)
Definition pK (ka : nat) : Z := Z.of_nat (P0K ka).
(* The factor of a level in every price: 360a + 207 at the level m = ka - 2 of the counter. *)
Definition cqK (ka : nat) : Z := (87 + 30 * p4 ka)%Z.
Lemma uK_l ka : (1 <= ka)%nat -> p4 ka = (3 * Z.of_N (lK ka) + 1)%Z.
Proof. intro H. pose proof (LpN_Z (ka - 1)) as E. replace (S (ka - 1)) with ka in E by lia. unfold lK. lia. Qed.
Lemma pK_l ka : pK ka = (23 * Z.of_N (lK ka) + 4)%Z.
Proof. unfold pK, P0K. lia. Qed.
(* The words that are 1, 2 and 3 below the last index at the size P0K. *)
Theorem P0K_words ka : (2 <= ka)%nat -> kapG 1 (S (P0K ka)) = N.of_nat (S (P0K ka)) /\ kapG 2 (P0K ka) = N.of_nat (P0K ka) /\
  kapG 3 (P0K ka) = N.of_nat (P0K ka) + 1.
Proof.
  intro K. pose proof (steady_B (ka - 1) (S (P0K ka)) ltac:(lia) ltac:(unfold P0K, lK; lia)) as N.
  pose proof (N (S (P0K ka)) 1). pose proof (N (P0K ka) 2). pose proof (N (P0K ka) 3). repeat split; lia.
Qed.
