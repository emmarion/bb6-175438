(* 1 former file, as a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb e9_to_e16_pi c3_to_d16_seeds d27_to_d36_late e22_to_e57_ev e25_to_e67_next
 e63_to_e72_lev.
From L3 Require lin3e82_word.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e74_cyc.
Import lin3e82_word lin3d16_seeds lin3d25_comp lin3d25_train lin3d27_death lin3e15_psi lin3e22_fam lin3e23_body lin3e23_seq lin3e56_memo lin3e63_step lin3e65_const lin3e67_step lin3e67_lock lin3e69_lci lin3e69_seq
 lin3e69_stop lin3e69_size lin3e22_stop lin3e72_lev.
(* Visit 0 is the initial crossing. Visit S i is cycle i. The visit number
   indexes the same geometric sequence before and after the first return. *)
Definition visitX (m j : nat) := xs (x0Kap (m + 2)) (DKap (m + 2)) j.
Definition visitV m l j := EvEOf (lp l) (visitX m j).
Definition visitFb m l j :=
  visitV m l j - 24 * LN_ (lp l) + 3 * Z.of_N (visitX m j) - 320 * aL m - 108.
(* The gap in front of the register with counter j, the row that it leaves, and the blanks behind the train that it reads. The start has the counter 0, visit j
   has j + 1. *)
Definition visitG m l j : N := Z.to_N (6 * LN_ (lp l) - Z.of_N (visitX m j) - 138 * aL m - 46).
Definition visitN m l j := visitV m l j + 8 * LN_ (lp l) - Z.of_N (visitX m j) + 8.
Definition visitU m l j : N := Z.to_N (visitV m l j + 6 * Z.of_nat (lp l) + 20).
Lemma k1_488 : k1 488 = 488.
Proof. (lazymatch goal with |- @eq ?A _ ?b => vm_cast_no_check (@eq_refl A b) end). Qed.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation k := (kOf l).
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation xq := (xqN (m0 + 2)).
Lemma kap4 : Z.of_N (p4 (m0 + 2)) = 12 * a + 4.
Proof.
  rewrite lin3e19_can.p4_NZ. pose proof (lev_a4 m0 l Hm HL) as A4.
  replace (Z.of_nat (m0 + 2)) with (Z.succ (Z.of_nat (S m0))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma xs15 j : 15 * Z.of_N (xs (x0Kap (m0 + 2)) (DKap (m0 + 2)) j) = (828 + 1440 * a) * 16 ^ Z.of_nat j + 960 * a + 312.
Proof.
  pose proof (xs_closed (m0 + 2) j) as E. pose proof kap4 as K4.
  assert (EW : Z.of_N (16 ^ N.of_nat j) = 16 ^ Z.of_nat j) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  assert (ED : Z.of_N (DKap (m0 + 2)) = 960 * a + 312) by (unfold DKap; lia).
  assert (EC : Z.of_N (cKap (m0 + 2)) = 828 + 1440 * a) by (unfold cKap; lia).
  apply (f_equal Z.of_N) in E. rewrite N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul, EW, ED, EC in E.
  change (Z.of_N 15) with 15 in E. rewrite E. ring.
Qed.
(* The counter reads the last mark of the A stack. *)
Lemma visit_zA i : Z.of_N (visitX m0 (S i)) = - 552 * a - 160 - 4 * zA p gA gB i.
Proof.
  pose proof (xs15 (S i)) as E. rewrite Nat2Z.inj_succ, Z.pow_succ_r in E by lia. destruct (z_closed m0 l Hm HL i) as [A _]. unfold visitX. lia.
Qed.
Lemma k_le : (2 * k + m0 + 3 <= p)%nat.
Proof.
  pose proof (lev_pa m0 l Hm HL) as Pa. pose proof (lev_am m0 l Hm HL) as Am. rewrite (kOf_val m0 l Hm HL).
  pose proof (Nat.div_mod_eq (p - m0 - 5) 2) as D. lia.
Qed.
Lemma P4_L : 4 * P4 = 3 * L + 1.
Proof. pose proof (lev_L4 m0 l Hm HL) as L4. rewrite Nat2Z.inj_succ, Z.pow_succ_r in L4 by lia. lia. Qed.
Lemma P4_big : 1000000 <= P4.
Proof.
  pose proof (lev_pa m0 l Hm HL) as Pa.
  assert (4 ^ 10 <= P4) by (apply Z.pow_le_mono_r; lia). change (4 ^ 10) with 1048576 in *. lia.
Qed.
Lemma Q_P4 : Q = P4 * P4. Proof. apply pow4_sq. Qed.
Lemma Q_big : 1000000 * P4 <= Q.
Proof. rewrite Q_P4. pose proof P4_big. nia. Qed.
Lemma base_room : 1024 * (3 * a + 1) <= 3 * L + 1 /\ 5 <= a.
Proof.
  pose proof (lev_am m0 l Hm HL). pose proof (lev_pa m0 l Hm HL).
  split; [|lia]. rewrite (lev_a4 m0 l Hm HL), (lev_L4 m0 l Hm HL).
  change 1024 with (4 ^ 5). rewrite <- Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia.
Qed.
Lemma visit_fit j d : (2 * j + m0 + 3 + d <= p)%nat ->
  4 ^ Z.of_nat d * ((1440 * a + 828) * 16 ^ Z.of_nat j) <= 32 * P4.
Proof.
  intro Fit. destruct base_room as [_ A].
  assert (H : 16 * (4 ^ Z.of_nat d * ((3 * a + 1) * 16 ^ Z.of_nat j)) <= P4).
  { rewrite (pw_i m0 l Hm HL j). change 16 with (4 ^ 2).
    rewrite <- !Z.pow_add_r by lia. apply Z.pow_le_mono_r; lia. }
  eapply Z.le_trans with (4 ^ Z.of_nat d * (512 * ((3 * a + 1) * 16 ^ Z.of_nat j))).
  - apply Z.mul_le_mono_nonneg_l; [lia|]. rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r; lia.
  - lia.
Qed.
Lemma visit_price j : 15 * visitV m0 l j = 4096 * Q - 480 * (P4 * Z.of_N (visitX m0 j)) - 76.
Proof.
  unfold visitV. change (EvEOf p (visitX m0 j)) with (EvEOf p (visitX m0 j)).
  rewrite EvEOf_15, N2Z.inj_add, N2Z.inj_mul, lin3e19_can.p4_NZ.
  change (Z.of_N 2) with 2. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. rewrite Q_P4. ring.
Qed.
Lemma visit_drop j : visitV m0 l j - visitV m0 l (S j) =
  32 * (P4 * ((1440 * a + 828) * 16 ^ Z.of_nat j)).
Proof.
  pose proof (xs15 j) as X. pose proof (xs15 (S j)) as Y.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in Y by lia.
  assert (D : Z.of_N (visitX m0 (S j)) = Z.of_N (visitX m0 j) + (1440 * a + 828) * 16 ^ Z.of_nat j)
    by (unfold visitX; lia).
  pose proof (visit_price j). pose proof (visit_price (S j)) as V. rewrite D in V. lia.
Qed.
Lemma visit_room j : (j <= k)%nat ->
  6 <= 6 * L - Z.of_N (visitX m0 j) - 138 * a - 46 /\
  Q <= visitN m0 l j /\ 4100 <= visitFb m0 l j.
Proof.
  intro Hj. pose proof k_le. pose proof (visit_fit j 0 ltac:(lia)) as F.
  change (4 ^ Z.of_nat 0) with 1 in F. destruct base_room. pose proof P4_L. pose proof P4_big.
  assert (U : Z.of_N (visitX m0 j) <= 3 * P4) by (unfold visitX; pose proof (xs15 j); lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ P4 ltac:(lia) U) as M.
  pose proof (visit_price j). pose proof Q_P4. pose proof Q_big. unfold visitFb, visitN. lia.
Qed.
Lemma gbc : Z.of_N (lin3r20_round.gB (2 * p + 4) 0) + Z.of_nat (lin3m2_ahalf.cOv (2 * p + 4)) = 2 * Z.of_nat p + 8.
Proof.
  pose proof (lev_p m0 l Hm HL) as E.
  assert (K1 : k1 (2 * p + 4) = 2 * Z.of_nat p + 4).
  { destruct (Nat.eq_dec m0 1) as [->|Hne].
    - cbn [pk] in E. replace p with 242%nat by (cbn in E; lia). exact k1_488.
    - destruct (statsE m0 p ltac:(lia) E) as (_ & _ & _ & _ & _ & _ & _ & _ & X & _). exact X. }
  replace (2 * p + 4)%nat with (S (2 * p + 3)) by lia. rewrite cells0_k, cOv_k.
  replace (S (2 * p + 3)) with (2 * p + 4)%nat by lia. rewrite K1. lia.
Qed.
Lemma gOf_val x g : gOf p x g = Z.of_N g - EvEOf p x - 6 * Z.of_nat p - 20.
Proof. pose proof gbc as G. unfold gOf, lifeOf. lia. Qed.
Lemma aOf_val x G : aOf p x G = EvEOf p x + Z.of_N G + 2 * L + 3 * Z.of_nat p + 20.
Proof.
  destruct (EvF_lv m0 l Hm HL) as [_ Ecw]. destruct (level_num _ _ HL) as (Hp & _). pose proof (qK_k p Hp) as Eq.
  unfold aOf. rewrite Ecw. lia.
Qed.
(* Every register of the counter, the one of the start too, crosses its train to an overflow. *)
Lemma visit_prem j : (j <= k)%nat -> (6 <= visitG m0 l j)%N /\
  Ew (wFresh (S p)) - Z.of_N (visitG m0 l j - 2) = Z.of_N (visitX m0 j + 2 * p4 (S p)).
Proof.
  intro J. destruct (visit_room j J) as [G _]. destruct (EvF_lv m0 l Hm HL) as [E _]. pose proof (lev_L4 m0 l Hm HL).
  rewrite N2Z.inj_add, N2Z.inj_mul, lin3e19_can.p4_NZ. change (Z.of_N 2) with 2. unfold visitG. lia.
Qed.
Lemma visit_row j : (j <= k)%nat -> aOf p (visitX m0 j) (visitG m0 l j) = visitN m0 l j + 2.
Proof. intro J. destruct (visit_room j J) as [G _]. pose proof (lev_pa m0 l Hm HL). rewrite aOf_val. unfold visitG, visitN, visitV. lia. Qed.
Theorem visit_fresh j Fb : (j <= k)%nat -> 0 <= gOf p (visitX m0 j) Fb -> FreshRun p (visitX m0 j) (visitG m0 l j) Fb.
Proof.
  intros J F. destruct (visit_prem j J) as [G E]. pose proof k_le. pose proof (lev_pa m0 l Hm HL). pose proof (lev_am m0 l Hm HL).
  exact (counter_all p (m0 + 2) ltac:(lia) ltac:(lia) ltac:(lia) j ltac:(lia) _ Fb G E F).
Qed.
(* One cycle, straight from the marks of the two stacks. *)
Theorem cyc_ok i Fb : (i < k)%nat -> 0 <= gOf p (xq i) Fb ->
  CycOK p (Z.to_nat gA) (Z.to_nat gB) (Z.to_nat (lNA l)) i (xq i) Fb /\
  FbN p (Z.to_nat gA) (Z.to_nat gB) i (xq i) = Z.to_N (visitFb m0 l (S i)) /\
  n3 p (Z.to_nat gA) (Z.to_nat gB) i (xq i) = Z.to_nat (visitN m0 l (S i)).
Proof.
  intros Hi HF. destruct (level_num _ _ HL) as (Hp & HgA & HgB). pose proof (level_na _ _ HL) as HNA. pose proof (lev_pa m0 l Hm HL).
  destruct (consts (S p) ltac:(lia)) as (EUA & ECA & _). destruct (consts p ltac:(lia)) as (_ & ECB & EKd).
  destruct (levC m0 l Hm HL) as (UA & _ & CA & CB & KD & WA' & WB'). pose proof (lev_L4 m0 l Hm HL) as L4.
  assert (Aff : affineTo p gA gB (S i)) by (intros j Hj; apply (kOf_aff m0 l Hm HL j); lia).
  destruct (z_eq p gA gB Hp HgA HgB (S i) Aff i ltac:(lia)) as [EA EB].
  destruct (affine_runs p gA gB Hp HgA HgB (S i) ltac:(lia) Aff) as (Ar & Br & HA0).
  destruct (z_closed m0 l Hm HL 0) as [A0 B0]. change (16 ^ Z.of_nat 0) with 1 in A0. destruct (z_closed m0 l Hm HL i) as [_ Bi].
  destruct (visit_room (S i) Hi) as (G & N & B). pose proof (visit_zA i) as X. pose proof base_room.
  assert (F1 : Uout (S p) + eAend p (Z.to_nat gA) (Z.to_nat gB) i = 6 * L - Z.of_N (visitX m0 (S i)) - 138 * a - 46).
  { unfold eAend. rewrite stepm_eq, EA, ECA, EUA. unfold gd. rewrite lin3d32_climb.six_Lp. unfold muZ. fold (WA p). lia. }
  assert (F2 : GN p (Z.to_nat gA) (Z.to_nat gB) i = visitG m0 l (S i)) by (unfold GN; rewrite F1; reflexivity).
  assert (F3 : n3 p (Z.to_nat gA) (Z.to_nat gB) i (xq i) = Z.to_nat (visitN m0 l (S i))).
  { unfold n3. rewrite F2. change (xq i) with (visitX m0 (S i)). rewrite (visit_row (S i) Hi). f_equal. lia. }
  assert (F4 : eBend p (Z.to_nat gA) (Z.to_nat gB) i (xq i) = Kd p + visitFb m0 l (S i)).
  { unfold eBend. rewrite eT_S, stepm_eq, EB, F3, ECB, EKd. unfold muZ. fold (WB p). unfold visitFb, visitN in *. lia. }
  split; [|split; [unfold FbN; rewrite F4; f_equal; lia|exact F3]].
  constructor; [exact Ar| |rewrite F2; exact (visit_fresh (S i) Fb Hi HF)|exact Br|rewrite F4; lia|lia].
  destruct (Ar i ltac:(lia)) as (A1 & A2 & A3 & _). unfold mOK. fold (eAend p (Z.to_nat gA) (Z.to_nat gB) i). repeat split; try assumption. lia.
Qed.
End Real.
End lin3e74_cyc.
