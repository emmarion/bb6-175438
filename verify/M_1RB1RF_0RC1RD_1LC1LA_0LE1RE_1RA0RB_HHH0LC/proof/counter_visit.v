(* The visits of the counter on an early level: the counter value, the price and the row of each visit. *)
From BusyCoq Require Import Individual62.
From Coq Require Import NArith ZArith Lia.
From L3 Require fall_early fall_early_value machine_rules register_climb register_late register_round.
From L3 Require Import counter_level counter_pass register_size.
Import machine_rules fall_early_value register_climb counter_fall counter_cycle counter_level register_late counter_level_numbers counter_level_sizes.
Local Open Scope Z_scope.
(* The register of visit j has the price 4 visitY m j + 24 4^p, for the start as for every other. *)
Definition visitP m j := 4 * visitY m j + 18 * LN_ (lp m) + 6.
Definition visitV m j := fall_early.exitV (lp m) (S (lp m)) (visitP m j).
Definition visitFb m j :=
  visitV m j - 24 * LN_ (lp m) + 12 * visitY m j - 320 * aL m - 108.
(* The row that visit j leaves, and the blanks behind the train that it reads. The start has the counter 0, visit j has j + 1. *)
Definition visitN m j := visitV m j + 8 * LN_ (lp m) - 4 * visitY m j + 8.
Definition visitU m j : N := Z.to_N (visitV m j + 6 * Z.of_nat (lp m) + 20).
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat).
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp m0)).
Local Notation k := (kOf m0).
Local Notation P4 := (p4 (lp m0)).
Local Notation Q := (p4 (lp m0) * p4 (lp m0)).
Lemma k_le : (2 * k + m0 + 3 <= p)%nat.
Proof. rewrite <- (counter_level_stop.kOf_par m0). destruct (Nat.even m0); lia. Qed.
Lemma P4_L : 4 * P4 = 3 * L + 1.
Proof. pose proof (lev_L4 m0) as L4. rewrite fourS in L4. lia. Qed.
Lemma P4_big : 1000000 <= P4.
Proof.
  pose proof (lev_pa m0) as Pa.
  pose proof (compare_p4 10 (lp m0) ltac:(lia) : 1048576 <= P4). lia.
Qed.
Lemma Q_big : 1000000 * P4 <= Q.
Proof. pose proof P4_big. apply Z.mul_le_mono_nonneg_r; lia. Qed.
Hypothesis Hm : (1 <= m0)%nat.
Lemma base_room : 1024 * (3 * a + 1) <= 3 * L + 1 /\ 5 <= a.
Proof.
  pose proof (lev_am m0). pose proof (lev_pa m0).
  split; [|lia]. rewrite (lev_a4 m0), (lev_L4 m0).
  change 1024 with (p4 5). rewrite <- p4plus. apply compare_p4; lia.
Qed.
Lemma visit_price j : 15 * visitV m0 j = 4096 * Q - 1920 * (P4 * visitY m0 j) - 76.
Proof using Type. clear Hm.
  unfold visitV. rewrite fall_early.exitV_15. replace (S (S p + p)) with (2 * p + 2)%nat by lia. rewrite double_power.
  replace (visitP m0 j) with (4 * visitY m0 j + 24 * P4) by (pose proof P4_L; unfold visitP; lia). change (p4 2) with 16. ring.
Qed.
Lemma visitV_le j : visitV m0 j <= 530 * Q.
Proof.
  pose proof (visit_price j). pose proof Q_big. pose proof P4_big.
  assert (0 <= P4 * visitY m0 j) by (pose proof (visitY_pos m0 j); unfold startY in *; pose proof (lev_am m0); apply Z.mul_nonneg_nonneg; lia). lia.
Qed.
Lemma visit_drop j : visitV m0 j - visitV m0 (S j) = 128 * (P4 * growth m0 j).
Proof using Type. clear Hm.
  assert (D : visitY m0 (S j) = visitY m0 j + growth m0 j) by (pose proof (visitY_15 m0 j); pose proof (visitY_S m0 j); lia).
  pose proof (visit_price j). pose proof (visit_price (S j)) as V. rewrite D, Z.mul_add_distr_l in V. lia.
Qed.
Lemma visit_room j : (j <= k)%nat ->
  visitP m0 j <= AP (S p) + 2 /\
  Q <= visitN m0 j /\ 4100 <= visitFb m0 j.
Proof.
  intro Hj. pose proof k_le. pose proof (growth_fit m0 j 2 ltac:(lia)) as F. change (p4 2) with 16 in F. destruct (counter_level_stop.levK_le m0 Hm) as [K1 KP].
  destruct base_room. pose proof P4_L. pose proof P4_big.
  assert (U : 4 * visitY m0 j <= 3 * P4) by (pose proof (visitY_15 m0 j); destruct (Nat.even m0); lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ P4 ltac:(lia) U) as M.
  pose proof (visit_price j). pose proof (visitY_pos m0 j) as Y0. unfold startY in Y0. pose proof Q_big.
  pose proof (size_costs.room_bounds (S p)) as [R _]. pose proof (register_round.Lp_pos p). pose proof (lev_pa m0). pose proof (lev_Lp m0).
  assert (L1 : LN_ (S p) = 4 * L + 1) by (unfold LN_; rewrite word_block.LpN_S; lia). unfold visitFb, visitN, visitP. split; [lia|split; lia].
Qed.
Lemma spill_val : fall_early.spill (2 * p + 4) = 6 * Z.of_nat p + 20.
Proof.
  pose proof (visit_sum m0 Hm) as K1.
  unfold fall_early.spill, word_cell_count.Tthr. rewrite K1. lia.
Qed.
(* Every register of the counter, the one of the start too, crosses its train. *)
Lemma visit_crosses j : (j <= k)%nat -> crosses p (S p) (visitP m0 j).
Proof.
  intro J. destruct (visit_room j J) as [G _]. pose proof (lev_pa m0). pose proof (lev_am m0). pose proof P4_L. pose proof (visitY_pos m0 j) as Y0. unfold startY in Y0. pose proof (four_pos p).
  split; [lia|]. split; [lia|]. split; [exact G|]. split; [|unfold visitP; lia].
  apply Z.even_spec. exists (2 * visitY m0 j + 9 * L + 3). unfold visitP. ring.
Qed.
Lemma visit_row j : exitRow p (S p) (visitP m0 j) = visitN m0 j + 2.
Proof using Type. clear Hm. unfold exitRow. fold (visitV m0 j). unfold visitN, visitP. unfold LN_. rewrite word_block.LpN_S. lia. Qed.
(* So it overflows behind the blanks that it reads. It leaves a row of visitN blanks, and g more stay on the tape. *)
Theorem visit_fresh j g K R : (j <= k)%nat -> 0 <= visitV m0 j ->
  Start p K (visitP m0 j) (visitU m0 j + N.of_nat g) R -[tm]->+
  walk_left_end.Barr0 (register_view.returned K ([S0]^^(Z.to_nat (visitN m0 j)) *> register_cost.WOv (2 * p + 4) *> [S0]^^g *> R)).
Proof.
  intros J V. replace (visitN m0 j) with (exitRow p (S p) (visitP m0 j) - 2) by (rewrite visit_row; ring). unfold Start. rewrite <- (Str_app_assoc (register_cost.WOv _)).
  apply (fresh_row _ _ _ _ _ _ _ _ (visit_crosses j J)); [lia|]. fold (visitV m0 j). rewrite spill_val. unfold visitU. lia.
Qed.
(* Every visit that the list keeps still has a positive price behind it. *)
Lemma visit_pos j : (2 * j + m0 + 2 <= p)%nat -> 0 <= visitV m0 j.
Proof.
  intro J. pose proof (visitY_15 m0 j) as X. pose proof (growth_fit m0 j 1 ltac:(lia)) as F. change (p4 1) with 4 in F.
  destruct (counter_level_stop.levK_le m0 Hm) as [K1 KP]. destruct base_room as [Ra A5]. pose proof P4_L. pose proof P4_big.
  assert (U : 60 * visitY m0 j <= 127 * P4) by (destruct (Nat.even m0); lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ P4 ltac:(lia) U). assert (1 <= P4 * P4) by (apply (Z.mul_le_mono_nonneg 1 P4 1 P4); lia).
  pose proof (visit_price j) as V. lia.
Qed.
End Real.
