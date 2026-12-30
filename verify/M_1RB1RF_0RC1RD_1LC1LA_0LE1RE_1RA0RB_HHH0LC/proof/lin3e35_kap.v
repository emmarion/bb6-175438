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
(* Padding a word with D's increments its index and its length equally.
   Thus the last few places determine the excess cell count. *)
Lemma pad_digits m q r x : (q <= m)%nat -> r < LpN q ->
  x + N.of_nat q = N.of_nat m + r ->
  x < LpN m /\ blkN m x = repeat pD (m-q) ++ blkN q r.
Proof.
  intros H L. revert x. induction H as [|m H IH]; intros x X.
  - replace x with r by lia. rewrite Nat.sub_diag. now split.
  - destruct (IH (x-1) ltac:(lia)) as [B W]. split; [rewrite LpN_S; lia|].
    rewrite blkN_D by lia. rewrite W. replace (S m-q)%nat with (S (m-q)) by lia. reflexivity.
Qed.
Lemma pad_cells m q r x : (q <= m)%nat -> r < LpN q ->
  x + N.of_nat q = N.of_nat m + r ->
  x < LpN m /\ cellsW (blkN m x) + N.of_nat q = N.of_nat m + cellsW (blkN q r).
Proof.
  intros H L E. destruct (pad_digits m q r x H L E) as [B W].
  split; [exact B|]. rewrite W, cellsW_app, cellsW_rep. cbn [ccl]. lia.
Qed.
Lemma no_repeat a j w : a <> pBp -> ~In pBp w -> ~In pBp (repeat a j ++ w).
Proof.
  intros H N I. apply in_app_iff in I as [I|I]; [apply repeat_spec in I; congruence|auto].
Qed.
Lemma center_cells m r : (1 <= m)%nat -> N.of_nat m <= r+1 -> r <= N.of_nat m+1 ->
  cellsW (blkN m r) + r = 2 * N.of_nat m /\ ~In pBp (blkN m r).
Proof.
  intros M Lo Hi. set (x := r+1-N.of_nat m).
  assert (B : x=0 \/ x=1 \/ x=2) by (unfold x; lia).
  destruct (pad_digits m 1 x r M ltac:(change (LpN 1) with 5; lia) ltac:(unfold x; lia)) as [_ W].
  rewrite W. split.
  - rewrite cellsW_app, cellsW_rep. cbn [ccl].
    assert (A : cellsW (blkN 1 x) + x = 2) by (destruct B as [->|[->| ->]]; reflexivity).
    unfold x in *. lia.
  - apply no_repeat; [discriminate|]. destruct B as [->|[->| ->]]; cbv; intuition discriminate.
Qed.

(* Identify the leading digits once, even for the proofs which
   need the word itself rather than just its cell count. *)
Lemma top_CDB k c n r : 1 <= c <= 3 -> r < LpN k ->
  N.of_nat n + c + r = 46 * LpN k + 15 + N.of_nat k ->
  blkN n (LpN n - c) = repeat pA (n-(k+3)) ++ pC :: pD :: pB :: blkN k r.
Proof.
  intros C R E. set (a := (n - (k+3))%nat).
  replace n with (a + S (S (S k)))%nat by (unfold a; lia).
  rewrite blk_tops by (try rewrite !LpN_S; lia). f_equal.
  rewrite (blkN_C (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_D (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_B k) by (rewrite !LpN_S; lia).
  rewrite !LpN_S. do 4 f_equal. lia.
Qed.
Lemma top_BBC k c n r : 1 <= c <= 3 -> r < LpN k ->
  N.of_nat n + c + r = 23 * LpN k + 7 + N.of_nat k ->
  blkN n (LpN n - c) = repeat pA (n-(k+3)) ++ pB :: pB :: pC :: blkN k r.
Proof.
  intros C R E. set (a := (n - (k+3))%nat).
  replace n with (a + S (S (S k)))%nat by (unfold a; lia).
  rewrite blk_tops by (try rewrite !LpN_S; lia). f_equal.
  rewrite (blkN_B (S (S k))) by (rewrite !LpN_S; lia).
  rewrite (blkN_B (S k)) by (rewrite !LpN_S; lia).
  rewrite (blkN_C k) by (rewrite !LpN_S; lia).
  rewrite !LpN_S. do 4 f_equal. lia.
Qed.

(* The three offsets land one place before, at, or one place after
   the center of the same lower block. B costs two cells and C none. *)
Lemma offset_digits k q a b d :
  (1 <= q < k)%nat -> d <= 2 ->
  (a = pB /\ b = 2 * LpN q + d \/ a = pC /\ b + 1 = LpN q + d) ->
  let r := N.of_nat k + b in
  r < LpN k /\ cellsW (blkN k r) + d = N.of_nat k + ccl a /\
  blkN k r = repeat pD (k - S q) ++ a :: blkN q (N.of_nat q + d - 1).
Proof.
  intros Q D H r. pose proof (LpN_lin q).
  set (s := N.of_nat (S q) + b).
  assert (W : blkN (S q) s = a :: blkN q (N.of_nat q + d - 1)).
  { unfold s. destruct H as [[-> E]|[-> E]].
    - rewrite blkN_B by lia. do 2 f_equal. lia.
    - rewrite blkN_C by lia. do 2 f_equal. lia. }
  assert (L : s < LpN (S q)) by (unfold s; rewrite LpN_S; lia).
  destruct (pad_digits k (S q) s r ltac:(lia) L ltac:(unfold s,r;lia)) as [R A].
  rewrite A, W. split; [exact R|]. split; [|reflexivity].
  rewrite cellsW_app, cellsW_rep. cbn [cellsW ccl].
  pose proof (center_cells q (N.of_nat q+d-1) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma regular_tail k i d : (S (S i) <= k)%nat -> d <= 2 ->
  let r := N.of_nat k + (2 * LpN i + d) in
  r < LpN k /\ cellsW (blkN k r) + d = N.of_nat k + 2.
Proof.
  intros K D r. destruct (Nat.eq_dec i 0) as [Z|I].
  - subst i. unfold r. change (LpN 0) with 1. set (s := 4 + d).
    destruct (pad_cells k 2 s (N.of_nat k + (2*1+d)) K
      ltac:(change (LpN 2) with 21; unfold s; lia) ltac:(unfold s; lia)) as [R A].
    assert (V : cellsW (blkN 2 s) + d = 4).
    { unfold s. assert (d=0 \/ d=1 \/ d=2) as [->|[->| ->]] by lia; reflexivity. }
    split; lia.
  - destruct (offset_digits k i pB _ d ltac:(lia) D (or_introl (conj eq_refl eq_refl))) as [R [A _]].
    exact (conj R A).
Qed.

Lemma regular_width k i n c d : (S (S i) <= k)%nat -> 1 <= c <= 3 -> d <= 2 ->
  N.of_nat n + c + 2 * LpN i + d = 46 * LpN k + 15 ->
  kapG c n = N.of_nat n + 2 - d.
Proof.
  intros K C D E. destruct (regular_tail k i d K D) as [L A].
  unfold kapG. rewrite (top_CDB k c n _ C L ltac:(lia)), cellsW_repA.
  cbn [cellsW ccl]. lia.
Qed.
Lemma child_width k i n c d : (S (S i) <= k)%nat -> 1 <= c <= 3 -> d <= 2 ->
  N.of_nat n + c + 4 * LpN i + d = 92 * LpN k + 30 ->
  kapG c n = N.of_nat n + 1 - d /\
  (d = 1 -> ~In pBp (blkN n (LpN n - c))).
Proof.
  intros K C D E.
  destruct (offset_digits (S k) (S i) pC (4 * LpN i+d) d ltac:(lia) D
     ltac:(right; split; [reflexivity|rewrite LpN_S; lia])) as [R [A W]].
  unfold kapG. rewrite (top_BBC (S k) c n _ C R ltac:(rewrite LpN_S; lia)). split.
  - rewrite cellsW_repA. cbn [cellsW ccl] in *. rewrite LpN_S in R. lia.
  - intros ->. rewrite W. apply no_repeat; [discriminate|].
    cbn [In]. intros [X|[X|[X|X]]]; try discriminate.
    revert X. apply no_repeat; [discriminate|]. intros [H|H]; [discriminate|].
    exact (proj2 (center_cells (S i) (N.of_nat (S i) + 1 - 1) ltac:(lia) ltac:(lia) ltac:(lia)) H).
Qed.

(* At the center only three low blocks occur, all with no pBp. *)
Lemma near_P k c n d : (1 <= k)%nat -> 1 <= c <= 3 -> d <= 2 ->
  N.of_nat n + c + d = 46 * LpN k + 16 ->
  kapG c n = N.of_nat n + 1 - d.
Proof.
  intros K C D E. pose proof (LpN_lin k).
  set (r := N.of_nat k + d - 1).
  pose proof (center_cells k r K ltac:(unfold r; lia) ltac:(unfold r; lia)) as [W _].
  unfold kapG. rewrite (top_CDB k c n r C) by (unfold r; lia).
  rewrite cellsW_repA. cbn [cellsW ccl]. unfold r in *. lia.
Qed.
Lemma near_B k c n d : (1 <= k)%nat -> 1 <= c <= 3 -> d <= 2 ->
  N.of_nat n + c + d = 23 * LpN k + 8 ->
  kapG c n = N.of_nat n + 2 - d /\ ~In pBp (blkN n (LpN n - c)).
Proof.
  intros K C D E. pose proof (LpN_lin k).
  set (r := N.of_nat k + d - 1).
  pose proof (center_cells k r K ltac:(unfold r; lia) ltac:(unfold r; lia)) as [W N].
  unfold kapG. rewrite (top_BBC k c n r C) by (unfold r; lia). split.
  - rewrite cellsW_repA. cbn [cellsW ccl]. unfold r in *. lia.
  - apply no_repeat; [discriminate|]. cbn [In]. intuition discriminate.
Qed.
Definition lK (ka : nat) : N := LpN (ka - 1).
Definition P0K (ka : nat) : nat := N.to_nat (23 * lK ka + 4).
Definition PbK (ka : nat) : nat := S (P0K ka).
Definition PK (ka : nat) : nat := (2 * P0K ka + 2)%nat.
Lemma lK_4 ka : (1 <= ka)%nat -> 3 * lK ka + 1 = 4 ^ N.of_nat ka.
Proof. intro H. unfold lK. replace ka with (S (ka-1)) at 2 by lia. apply e0_to_e0_fastphi.lin3e0_fastphi.LpN_q. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let k := (ka - 1)%nat.
Let P0 := P0K ka.
Let P := PK ka.
Let sized : N.of_nat P + 2 * LpN 0 = 46 * LpN k + 12.
Proof. change (LpN 0) with 1. unfold P, PK, P0, P0K, lK, k. lia. Qed.
Theorem kap_K : kap P = N.of_nat P + 2.
Proof. pose proof sized. rewrite kap_kapG, (regular_width k 0 P 3 0) by (unfold k in *; lia). lia. Qed.
Theorem kap2_K : kapG 2 P = N.of_nat P + 1.
Proof. pose proof sized. rewrite (regular_width k 0 P 2 1) by (unfold k in *; lia). lia. Qed.
Theorem kap1_K : kapG 1 P = N.of_nat P.
Proof. pose proof sized. rewrite (regular_width k 0 P 1 2) by (unfold k in *; lia). lia. Qed.
Theorem kap1_qK : kapG 1 (S P) = N.of_nat P + 2.
Proof. pose proof sized. rewrite (regular_width k 0 (S P) 1 1) by (unfold k in *; lia). lia. Qed.
Theorem kap1_P0K : kapG 1 P0 = N.of_nat P0 + 3.
Proof.
  destruct (regular_tail k 0 0 ltac:(unfold k; lia) ltac:(lia)) as [R A].
  change (LpN 0) with 1 in R,A. unfold kapG.
  rewrite (top_BBC k 1 P0 _ ltac:(lia) R) by (unfold P0, P0K, lK, k; lia).
  rewrite cellsW_repA. cbn [cellsW ccl]. unfold P0, P0K, lK, k in *. lia.
Qed.
Theorem kap3_P0K : kapG 3 P0 = N.of_nat P0 + 1.
Proof.
  rewrite (proj1 (near_B k 3 P0 1 ltac:(unfold k;lia) ltac:(lia) ltac:(lia)
    ltac:(unfold P0, P0K, lK, k; lia))). lia.
Qed.
Theorem kap1_PE1K : kapG 1 (2 * S P + 1) = N.of_nat (2 * S P + 1) - 1.
Proof.
  pose proof sized. rewrite (proj1 (child_width k 0 (2 * S P + 1) 1 2
    ltac:(unfold k;lia) ltac:(lia) ltac:(lia) ltac:(lia))). lia.
Qed.
Theorem kap1_PEK : kapG 1 (2 * S P + 2) = N.of_nat (2 * S P + 2).
Proof.
  pose proof sized. rewrite (proj1 (child_width k 0 (2 * S P + 2) 1 1
    ltac:(unfold k;lia) ltac:(lia) ltac:(lia) ltac:(lia))). lia.
Qed.
End Kappa.
