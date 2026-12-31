From L3 Require Import d27_to_d36_late e21_to_e196_balance e25_to_e67_next e63_to_e72_lev e72_climb_to_climb e72_to_e76_num e74_to_e76_ev.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3s7_blk lin3e35_kap lin3e55_off.
Import lin3b1_jump lin3s7_blk lin3e65_const lin3e69_seq lin3e35_kap lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e36_ar.
Import lin3e56_memo lin3e63_step lin3e67_step lin3e74_cyc lin3e72_word lin3e69_stop lin3e76_num lin3e36_ar lin3e36_res.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma Ai5 j : 5 * Z.of_N (Ai j) + 1 = 16 ^ Z.of_nat j.
Proof. rewrite <- p16_NZ, <- (Ai_5 j). lia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Lemma P0K_real : P0K (m0 + 2) = (2 * p + 3)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HL) as Pa. unfold P0K, lK. replace (m0 + 2 - 1)%nat with (S m0) by lia.
  rewrite LpN_S. pose proof (LpN_eq m0) as EL. unfold aL in Pa. lia.
Qed.
Lemma lK_real : Z.of_N (lK (m0 + 2)) = 4 * a + 1.
Proof. unfold lK. replace (m0 + 2 - 1)%nat with (S m0) by lia. rewrite LpN_S. pose proof (LpN_eq m0) as EL. unfold aL. lia. Qed.
Lemma WK_real : Z.of_N (WK (m0 + 2)) = 16 * P4.
Proof.
  unfold PbK. rewrite P0K_real, N2Z.inj_pow, nat_N_Z. change (Z.of_N 2) with 2.
  replace (Z.of_nat (S (2 * p + 3))) with (4 + 2 * Z.of_nat p) by lia. rewrite Z.pow_add_r, Z.pow_mul_r by lia. reflexivity.
Qed.
Theorem GK_val j : 5 * Z.of_N (GK (m0 + 2) j) =
  160 * (P4 * ((1440 * a + 828) * 16 ^ Z.of_nat j)) + (1440 * a + 828) * 16 ^ Z.of_nat j - 160 * P4 - 2020 * a - 668.
Proof.
  rewrite (GKZ (m0 + 2) ltac:(lia) j). unfold Gz, cz. rewrite lK_real, WK_real, p16_NZ, <- (Ai5 j). ring.
Qed.
(* A gap that is d places before the last one is smaller by 16 ^ d. *)
Lemma GK_room j d : (j + d <= listEnd (m0 + 2))%nat ->
  16 ^ Z.of_nat d * Z.of_N (GK (m0 + 2) j) <= 256 * (P4 * P4).
Proof.
  intro J. apply (proj2 (lin3e78_old.fits_iff (m0 + 2) _ ltac:(lia))) in J. unfold lin3e78_old.fits, PbK in J. rewrite P0K_real in J.
  assert (Fit : (2 * j + m0 + 4 + 2 * d <= p)%nat) by lia. clear J.
  replace (16 ^ Z.of_nat d) with (4 ^ Z.of_nat (2 * d)) by (rewrite Nat2Z.inj_mul, Z.pow_mul_r by lia; reflexivity).
  set (d' := (2 * d)%nat) in *. pose proof (GK_val j) as G.
  pose proof (visit_fit m0 l Hm HL j (S d') ltac:(lia)) as U.
  pose proof (visit_fit m0 l Hm HL j 1 ltac:(lia)) as V.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in U by lia. change (4 ^ Z.of_nat 1) with 4 in V.
  set (C := (1440 * a + 828) * 16 ^ Z.of_nat j) in *.
  pose proof (lev_am m0 l Hm HL).
  assert (W : Z.of_N (GK (m0 + 2) j) <= 32 * (P4 * C)) by lia.
  pose proof (Z.mul_le_mono_nonneg_l _ _ (4 ^ Z.of_nat d') ltac:(lia) W).
  pose proof (Z.mul_le_mono_nonneg_l _ _ P4 ltac:(lia) U). lia.
Qed.
(* Every visit that the list keeps still has a positive price behind it. *)
Lemma visit_pos j : (2 * j + m0 + 4 <= p)%nat -> 0 <= visitV m0 l (S j).
Proof.
  intro J. pose proof (xs15 m0 l Hm HL (S j)) as X. fold (visitX m0 (S j)) in X. rewrite Nat2Z.inj_succ, Z.pow_succ_r in X by lia.
  assert (F : 64 * ((3 * a + 1) * 16 ^ Z.of_nat j) <= P4).
  { rewrite (pw_i m0 l Hm HL j). change 64 with (4 ^ 3). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  destruct (base_room m0 l Hm HL) as [Ra A5]. pose proof (P4_L m0 l Hm HL). pose proof (P4_big m0 l Hm HL).
  assert (W : 16 * 16 ^ Z.of_nat j <= (3 * a + 1) * 16 ^ Z.of_nat j) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (U : 15 * Z.of_N (visitX m0 (S j)) <= 127 * P4) by lia.
  pose proof (Z.mul_le_mono_nonneg_l _ _ P4 ltac:(lia) U). assert (1 <= P4 * P4) by (apply (Z.mul_le_mono_nonneg 1 P4 1 P4); lia).
  pose proof (visit_price m0 l Hm HL (S j)) as V. rewrite (Q_P4 m0 l Hm HL) in V. lia.
Qed.
Lemma list_fits j : (j <= listEnd (m0 + 2) <-> 2 * j + m0 + 4 <= p)%nat.
Proof. rewrite <- (lin3e78_old.fits_iff (m0 + 2) _ ltac:(lia)). unfold lin3e78_old.fits, PbK. rewrite P0K_real. lia. Qed.
(* THE GAP OF A VISIT. Of the visitFb blanks that a return leaves in front of the next visit, that visit reads visitU (S j).
   The others stand on the tape as a gap of the list. *)
Theorem visit_free j : (j <= listEnd (m0 + 2))%nat -> Z.to_N (visitFb m0 l j) = (visitU m0 l (S j) + N.of_nat (4 + N.to_nat (GK kap j)))%N.
Proof.
  intro J. apply list_fits in J. pose proof (visit_pos j J).
  pose proof (visit_drop m0 l Hm HL j) as D. pose proof (xs15 m0 l Hm HL j) as X. fold (visitX m0 j) in X.
  pose proof (GK_val j). pose proof (P4_L m0 l Hm HL). pose proof (lev_pa m0 l Hm HL).
  unfold visitU, visitFb in *. lia.
Qed.
(* The old list has one gap more on an odd level: the reentry reads that one itself. *)
Theorem list_end : listEnd (m0 + 2) = if Nat.even m0 then k else (k - 1)%nat.
Proof.
  destruct (kOf_par m0 l Hm HL) as [Po Pe]. pose proof (lin3e78_old.strip_length (m0 + 2) ltac:(lia)) as E. rewrite P0K_real in E.
  replace (Nat.even (m0 + 2)) with (Nat.even m0) in E by (rewrite Nat.add_comm; reflexivity).
  unfold Nat.odd in Po. destruct (Nat.even m0); [specialize (Pe eq_refl)|specialize (Po eq_refl)]; lia.
Qed.
End Real.
Section RealE.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation M2 := (S (S (lp l))).
Local Notation G1 := (G1E (lp l) (kOf l) (lgA l) (lgB l)).
(* The last visit of an even level reads as many blanks as every other. *)
Theorem g1_law : gF M2 (p - 1) G1 (visitU m0 l (S k)) = 0.
Proof.
  assert (H1 : (1 <= m0)%nat) by lia. pose proof (list_end m0 l H1 HL) as E. rewrite He in E.
  pose proof (visit_pos m0 l H1 HL k (proj1 (list_fits m0 l H1 HL k) ltac:(lia))).
  rewrite (g1_val m0 l Hm He HL), (proj1 (terminal_prices m0 l Hm He HL)). unfold visitU. lia.
Qed.
End RealE.
#[local] Unset Default Proof Using.
