From L3 Require Import d27_to_d36_late e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e63_to_e72_lev e72_climb_to_climb e72_to_e76_num
 e74_to_e76_ev e74_to_e91_irr.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3s7_blk lin3e35_kap lin3e55_off.
Import lin3b1_jump lin3s7_blk lin3e22_chk lin3e23_seq lin3e65_const lin3e65_lock lin3e69_lci lin3e69_seq lin3e35_kap lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e36_ar.
Import lin3e56_memo lin3e63_step lin3e67_step lin3e67_lock lin3e74_cyc lin3e72_word lin3e72_climb lin3e69_stop lin3e76_num lin3e36_ar lin3e36_res
 lin3e36_resK lin3e29_chain.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma Ai5 j : 5 * Z.of_N (Ai j) + 1 = 16 ^ Z.of_nat j.
Proof. rewrite <- p16_NZ, <- (Ai_5 j). lia. Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Lemma P0K_real : P0K (m0 + 2) = (2 * p + 3)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. unfold P0K, lK. replace (m0 + 2 - 1)%nat with (S m0) by lia.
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
(* Each unit of space left after the fit test divides the gap bound by four. *)
Lemma GK_room j d : (2 * j + m0 + 4 + d <= p)%nat ->
  4 ^ Z.of_nat d * Z.of_N (GK (m0 + 2) j) <= 256 * (P4 * P4).
Proof.
  intro Fit. pose proof (GK_val j) as G.
  pose proof (visit_fit m0 l Hm HN HL j (S d) ltac:(lia)) as U.
  pose proof (visit_fit m0 l Hm HN HL j 1 ltac:(lia)) as V.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in U by lia. change (4 ^ Z.of_nat 1) with 4 in V.
  set (C := (1440 * a + 828) * 16 ^ Z.of_nat j) in *.
  pose proof (lev_am m0 l Hm HN HL).
  assert (W : Z.of_N (GK (m0 + 2) j) <= 32 * (P4 * C)) by lia.
  pose proof (Z.mul_le_mono_nonneg_l _ _ (4 ^ Z.of_nat d) ltac:(lia) W).
  pose proof (Z.mul_le_mono_nonneg_l _ _ P4 ltac:(lia) U). lia.
Qed.
(* At each visit the entire excess over its ordinary return is recorded
   in the gap. In particular this also covers the irregular first run. *)
Lemma visit_ready j B : (j <= k)%nat -> visitFb m0 l j <= B ->
  Good m0 l j (Z.to_N B) /\
  gK p K (xqN kap j) (Z.to_N B) = 4 + Z.of_N (GK kap j) + (B - visitFb m0 l j).
Proof.
  intros Hj HB. destruct (visit_room m0 l Hm HN HL j Hj) as (_ & _ & F).
  pose proof (visit_drop m0 l Hm HN HL j) as D. pose proof (xs15 m0 l Hm HN HL j) as X.
  pose proof (GK_val j). pose proof (P4_L m0 l Hm HN HL). pose proof (lev_pa m0 l Hm HN HL).
  unfold Good, visitFb in *. rewrite (gK_val m0 l Hm HN HL), Z2N.id by lia.
  fold (visitX m0 j) in X. cbv beta. change (EvEK p (xqN kap j)) with (visitV m0 l (S j)). lia.
Qed.
Lemma good_S i : (i < k)%nat -> Good m0 l (S i) (Z.to_N (FbZ p c K kap gA gB i)).
Proof.
  intro Hi. rewrite (FbZ_val m0 l Hm HN HL i Hi).
  exact (proj1 (visit_ready (S i) _ Hi (Z.le_refl _))).
Qed.
Theorem gap_law Fb0 i : (i < k)%nat ->
  gapZ p c K kap gA gB Fb0 (S i) = 4 + Z.of_N (GK (m0 + 2) (S i)).
Proof.
  intro Hi. unfold gapZ. cbn [FbQ Nat.add]. rewrite (FbZ_val m0 l Hm HN HL i Hi).
  rewrite (proj2 (visit_ready (S i) _ Hi (Z.le_refl _))). lia.
Qed.
Corollary gap_nat Fb0 i : (i < k)%nat ->
  Z.to_nat (gapZ p c K kap gA gB Fb0 (S i)) = (4 + N.to_nat (GK (m0 + 2) (S i)))%nat.
Proof. intro Hi. rewrite (gap_law Fb0 i Hi). lia. Qed.
Theorem fits_odd : Nat.odd m0 = true ->
  fitsK (m0 + 2) (k - i0K (m0 + 2) - 1) /\ (4 <= i0K (m0 + 2) + 1)%nat /\ (i0K (m0 + 2) + (k - i0K (m0 + 2) - 1) + 1 = k)%nat.
Proof.
  intro Ho. destruct (kOf_par m0 l Hm HN HL) as [Po _]. specialize (Po Ho).
  pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  apply Nat.odd_spec in Ho. destruct Ho as [r Er].
  assert (EI : i0K (m0 + 2) = (r + 3)%nat).
  { replace (m0 + 2)%nat with (kaP true r) by (unfold kaP; lia). apply (i0_P true r). }
  rewrite EI. unfold fitsK. rewrite EI. unfold PbK. rewrite P0K_real. repeat split; lia.
Qed.
End Real.
Section RealE.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HN : NumL l.
Hypothesis HL : LockedL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation k := (kOf l).
Local Notation M2 := (S (S (lp l))).
Local Notation G1 := (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
(* The even reentry reads exactly the next gap of the counter. *)
Theorem g1_law :
  gF M2 (p - 1) G1 (lin3e74_ctr.finalFb m0 l) = 4 + Z.of_N (GK (m0 + 2) k).
Proof.
  assert (H1 : (1 <= m0)%nat) by lia.
  rewrite (g1_val m0 l Hm He HN HL), (proj1 (terminal_prices m0 l Hm He HN HL)).
  change (visitV m0 l (S k)) with (EvEK p (xqN (m0+2) k)). rewrite <- (gK_val m0 l H1 HN HL).
  pose proof (kOf_ge2 m0 l H1 HN HL) as K2.
  pose proof (gap_law m0 l H1 HN HL 0%N (Nat.pred k) ltac:(lia)) as G.
  unfold gapZ in G. cbn [FbQ Nat.add] in G.
  rewrite (Skk m0 l H1 HN HL) in G. exact G.
Qed.
Theorem fits_even :
  fitsK (m0 + 2) (k - i0K (m0 + 2)) /\ (4 <= i0K (m0 + 2))%nat /\ (i0K (m0 + 2) + (k - i0K (m0 + 2)) = k)%nat /\
  (4 * (i0K (m0 + 2) + (k - i0K (m0 + 2))) + 2 * (m0 + 2) + 8 = PbK (m0 + 2))%nat.
Proof.
  destruct (ev_rt m0 l Hm He HN HL) as (r & t & Em & Hr & Ek & Ht & Kp & _).
  assert (EI : i0K (m0 + 2) = (r + 3)%nat).
  { replace (m0 + 2)%nat with (kaP false (r - 1)) by (unfold kaP; lia). rewrite (i0_P false (r - 1)). lia. }
  rewrite EI. unfold fitsK. rewrite EI. unfold PbK. rewrite (P0K_real m0 l ltac:(lia) HN HL). repeat split; lia.
Qed.
End RealE.
#[local] Unset Default Proof Using.
