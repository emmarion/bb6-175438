(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert e105_to_e107_skel
 e105_to_e707_train e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn e131_to_f44_vnil e138_to_e758_atom e17_to_f74_low
 e184_to_e227_upper e202_to_i05_turn e213_to_e220_choice e48_to_e88_norm e51_to_e111_item e51_to_e93_frz e683_to_e758_ice e708_to_x04_series
 e741_to_v11_wordall e77_to_perf_ta e82_to_e90_run e84_to_e714_step e84_to_zq_form e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res e93_to_e612_life
 m1_to_m2_reent v07_to_xb8_zeron v07_to_xs8_lad v16_to_xt6_lser w58_to_xs8_ladfold x48_to_xw8b_two.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xw8_fold.
(* The KE ladder as a fold of both words, for any odd e (inner residue 1 or 3), small register at any level w <= p, both head digits, StepB. The numbers
   keE keX keR keY keZ keM are those of lin3xw2_fold. *)
Import lin3t_round lin3c2_coll lin3e15_psi lin3e17_any lin3e82_tok lin3e88_dec lin3e90_dig lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry
 lin3c3_marker lin3d25_train lin3e0_fastphi lin3e17_val lin3e82_word lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e105_skel lin3e107_cfold
 lin3e111_conv lin3e93_frz lin3e98_frz0 lin3e93_sweep lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice
 lin3e683_rank lin3i03_meter lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3w58_tight lin3xi3_cell lin3f79_pot lin3xt6_core
 lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold lin3xw2_touch lin3xw2_tail lin3xw2_fold.
Local Opaque p4 lin3e111_marg.BQ vmk vend vtrain vfrzN.
Definition kwB (p w : nat) (g1 : N) : bool :=
  let e := keE p w g1 in let L := LpN w in let qz := N.of_nat w in
  (Nat.leb 2 w && Nat.leb w p && N.leb (bnE p) (g1 + 8 * L) && N.leb (N.of_nat (polyL w) + 12 * qz) (2 * e)
   && (N.leb (e + 12) (3 * L) || (N.leb (3 * L + 5 * qz) e && N.leb (e + 11) (6 * L))) && N.eqb (e mod 2) 1)%bool.
Lemma kwB_ok p w g1 : kwB p w g1 = true ->
  (2 <= w /\ w <= p) /\ bandR w (N.to_nat (keE p w g1)) /\ (g1 + 8 * LpN w = keE p w g1 + bnE p)%N.
Proof.
  unfold kwB. cbv zeta. intro H. repeat (apply andb_true_iff in H as [H ?]).
  apply Nat.leb_le in H. apply Nat.leb_le in H4. apply N.leb_le in H3, H2. apply N.eqb_eq in H0.
  assert (E : (g1 + 8 * LpN w = keE p w g1 + bnE p)%N) by (unfold keE; lia).
  split; [exact (conj H H4)|]. split; [|exact E]. unfold bandR. pose proof (LpN_eq w) as EL. generalize dependent (keE p w g1). intros e. intros.
  assert (E4 : N.to_nat e mod 2 = 1) by (change 2 with (N.to_nat 2) at 1; rewrite <- N2Nat.inj_mod, H0; reflexivity).
  generalize dependent (polyL w). intros pol. intros. split; [clear - H2; lia|]. split; [|exact E4].
  apply orb_true_iff in H1 as [H1|H1]; [left; apply N.leb_le in H1; lia|right].
  apply andb_true_iff in H1 as [A B]. apply N.leb_le in A, B. lia.
Qed.
Lemma kwY_eq p w g1 : kwB p w g1 = true -> (0 <= Z.of_N (6 * LpN (p + 1)) - Z.of_N (8 * LpN w) - 2 * Z.of_N (keE p w g1) - 20)%Z /\
  Z.to_nat (gapYn w (p + 1) (N.to_nat (keE p w g1))) = N.to_nat (keY p w g1).
Proof.
  intro H. destruct (kwB_ok p w g1 H) as ((Hw & Hp) & (B1 & B2 & B3) & _). destruct (deep_L w (p - w)) as (l3 & L1 & L2). replace (w + (p - w)) with p in * by lia.
  pose proof (cwx_fzcl w ltac:(lia)) as C. pose proof (frz_room0 w) as R.
  assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
  pose proof (Lp_ge5 w ltac:(lia)) as H5.
  pose proof (LpN_eq (p + 1)) as E1. pose proof (LpN_eq w) as E2.
  split; [lia|]. unfold gapYn, keY, keR, bnE. clear - B1 B2 C E1 E2 EL H5 Hw L1 L2 R;lia.
Qed.
Lemma kw_behind p w g1 g r : kwB p w g1 = true ->
  lnxt w (p + 1) (N.to_nat (keE p w g1)) (N.to_nat g) (p - w) r = tailO (keM p w g1) w (keY p w g1) (p + 1) g r.
Proof.
  intro CB. destruct (kwB_ok p w g1 CB) as ((Hw & Hp) & _). destruct (kwY_eq p w g1 CB) as (_ & EY). unfold keM.
  destruct (Nat.eqb w p) eqn:E.
  - apply Nat.eqb_eq in E. replace (p - w) with 0 by lia. cbn [lnxt]. unfold lend, tailO. cbn [List.map trainR]. rewrite EY. reflexivity.
  - apply Nat.eqb_neq in E. replace (p - w) with (S (p - 1 - w)) by lia. cbn [lnxt]. rewrite lbeh_train. unfold tailO.
    rewrite List.map_app, lin3d31_child.trainR_app. cbn [List.map trainR]. unfold tbeh. rewrite EY.
    replace (N.to_nat (keX p w g1)) with (3 * N.to_nat (keE p w g1) + 20) by (unfold keX; lia). reflexivity.
Qed.
Definition vkw (s : sst) (p w : nat) (g1 g2 : N) : option sst :=
  if (kwB p w g1 && N.leb (bnE (p + 1)) g2)%bool then
  match vfst s (keZ p w g1) with None => None | Some a => vtl a (keM p w g1) w (keY p w g1) (p + 1) (g2 - bnE (p + 1)) end
  else None.
Theorem kw_first s p w g1 g2 a : kwB p w g1 = true -> (bnE (p + 1) <= g2)%N -> vfst s (keZ p w g1) = Some a ->
  First s (ladO p g1 g2) (ladL p g1 g2) (tailO (keM p w g1) w (keY p w g1) (p + 1) (g2 - bnE (p + 1))) (tailC (keM p w g1) w (keY p w g1) (p + 1) (g2 - bnE (p + 1))) a.
Proof.
  intros CB CG HV. destruct (kwB_ok p w g1 CB) as ((Hw & Hp) & HE & Eg). destruct (kwY_eq p w g1 CB) as (PY & _).
  set (g := (g2 - bnE (p + 1))%N).
  assert (G2 : N.to_nat g2 = Nfz (p + 1) + N.to_nat g) by (unfold g, bnE in *; lia).
  destruct (lin3xw2_fold.tailO_list (keM p w g1) w (keY p w g1) (p + 1) g) as (Mb & EB & LB).
  set (Mo := fzBL p (N.to_nat g1) ++ fzBL (p + 1) (N.to_nat g2)).
  assert (EO : forall r, ladO p g1 g2 r = Mo *> r) by (intro r; unfold ladO, Mo; rewrite Str_app_assoc, <- !fzB_L; reflexivity).
  assert (LO : ladL p g1 g2 = length Mo) by (unfold ladL, Mo; rewrite length_app; reflexivity).
  rewrite LO, <- LB. destruct (deep_L w (p - w)) as (l3 & L1 & L2). replace (w + (p - w)) with p in L1 by lia.
  assert (EX : N.to_nat (keZ p w g1) = lfst w (N.to_nat (keE p w g1)) (p - w)).
  { unfold keZ. destruct (Nat.eqb w p) eqn:E; [apply Nat.eqb_eq in E|apply Nat.eqb_neq in E].
    - replace (p - w) with 0 by lia. unfold keX. cbn [lfst]. lia.
    - destruct (p - w) as [|j] eqn:Ej; [lia|]. cbn [lfst]. replace (w + S j) with p by lia. rewrite LpN_eq. lia. }
  apply (lin3xw2_fold.vfst_first s (keZ p w g1) _ _ Mo Mb a EO EB); [| |exact HV].
  - intros D K l n r HS. rewrite EX, <- (kw_behind p w g1 g r CB). unfold ladO. rewrite G2.
    refine (touchL w (p + 1) (N.to_nat (keE p w g1)) (N.to_nat g) (p - w) (fzr p) Hw HE ltac:(lia) _ (N.to_nat g1) _ D K l n r HS).
    + replace (w + (p - w)) with p by lia. apply fzr_eq.
    + replace (w + (p - w)) with p by lia. pose proof (frz_room0 p). unfold E. replace (w + (p - w)) with p by lia. pose proof (LpN_eq w). unfold bnE in Eg. clear - Eg H H0 L1 L2;lia.
  - unfold Mo. rewrite length_app, G2, (word_cells (p + 1) (N.to_nat g) ltac:(lia)), LB. unfold tailC.
    pose proof (frz_room0 p) as F1. pose proof (frz_room0 w) as F2. pose proof (LpN_eq w) as Z1. pose proof (LpN_eq (p + 1)) as Z2. pose proof (LpN_eq p) as Z3.
    assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
    destruct HE as (_ & HE & _). rewrite EX.
    assert (LF : lfst w (N.to_nat (keE p w g1)) (p - w) = 3 * N.to_nat (keE p w g1) + 20 /\ l3 = 0 \/ lfst w (N.to_nat (keE p w g1)) (p - w) = 6 * Lp p).
    { destruct (p - w) as [|j] eqn:Ej; [left; replace p with w in L1 by (clear - Ej Hp;lia); cbn [lfst]; (clear - L1 L2;lia)|right; cbn [lfst]; replace (w + S j) with p by (clear - Ej Hp;lia); reflexivity]. }
    unfold keY, keR, bnE in *. unfold fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *.
    generalize dependent (keE p w g1). intros e. intros. clear EB EO HV CB. clear - EL Eg F1 F2 HE Hw L1 L2 LF PY Z1 Z2 Z3 g;lia.
Qed.
Theorem kw_motion s p w g1 g2 t : vkw s p w g1 g2 = Some t -> StepB s (ladO p g1 g2) (ladL p g1 g2) t.
Proof.
  unfold vkw. intro H.
  destruct (kwB p w g1 && N.leb (bnE (p + 1)) g2)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CG]. apply N.leb_le in CG.
  destruct (vfst s _) as [a|] eqn:E1; [|discriminate].
  pose proof (kw_first s p w g1 g2 a CB CG E1) as F1.
  pose proof (first_join _ _ _ _ _ _ _ F1 (vtl_okL _ _ _ _ _ _ _ H)) as SL.
  destruct (vtl_split _ _ _ _ _ _ _ H) as (u & v & S1 & RK & E6 & E7).
  split; [|exact SL]. split; [exact (lin3f79_base.StepOKL_weak _ _ _ _ SL)|]. intro A.
  assert (U : valid u).
  { destruct A as (W & G & R). destruct (F1 W G R) as (R1 & _). destruct (R1 0inf 0 0inf) as (W1 & G1 & n1 & HR1 & _).
    destruct (S1 W1 G1 HR1 0inf 0 0inf) as (W2 & G2 & n2 & HR2 & _). exists W2, G2. exact HR2. }
  pose proof (train_rank _ _ _ E6) as T6. rewrite dtsN_length in T6. pose proof (end_rank _ _ _ _ E7) as T7.
  assert (WK : rank s <= rank a /\ canStart s).
  { clear -E1. destruct s as [[[k hd] q] I]. unfold vfst in E1. destruct k; try (destruct hd; discriminate E1).
    destruct hd as [|x [|y hd]]; [| |discriminate E1]; try unfold vlow in E1; (destruct (Nat.eqb (bres I) 0); [|discriminate]); cbv zeta in E1; split;
     [price_branches E1|lower_cases E1|price_branches E1|lower_cases E1]. }
  destruct WK as (WK & FL). destruct (kwB_ok p w g1 CB) as ((Hw & Hp) & HE & Eg).
  assert (WP : (Z.of_nat (ladL p g1 g2) <= 68 * p4 (p + 1) + Z.of_N (g2 - bnE (p + 1)))%Z).
  { pose proof (cell_rate p) as C1. pose proof (cell_rate (p + 1)) as C2.
    assert (P1 : p4 (p + 1) = (4 * p4 p)%Z) by (replace (p + 1) with (S p) by lia; apply lin3e105_skel.p4S'). pose proof (p4_pos p) as P0.
    pose proof (frz_room0 (p + 1)) as HN. pose proof (frz_room0 p) as HN0.
    assert (Hg1 : N.to_nat g1 <= Nfz p).
    { destruct HE as (_ & HE & _). pose proof (LpN_eq w). unfold bnE in Eg. generalize dependent (keE p w g1). intros. lia. }
    unfold ladL, fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *. unfold bnE in *. lia. }
  exact (frozen_cost s (p + 1) (g2 - bnE (p + 1))%N _ v t A FL ltac:(lia) ltac:(lia) ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E6) E7) WP).
Qed.
End lin3xw8_fold.

Module lin3xw8_kfold.
(* The ladder on the side K1 as a fold of both words, for any odd e (inner residue 1 or 3), small register at any level w <= p - 1: the test k1B, what
   stands behind the first blank (k1_behind) and the first event (k1_first). kN, kM, ladE, ladX, ladR, ladY are those of lin3xw2_kfold. *)
Import Lia lin3c2_coll lin3d25_train lin3e0_fastphi lin3e17_val lin3e50_btrain lin3e105_skel lin3e107_cfold lin3e111_conv lin3e758_cash lin3e758_atom
 lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3v07_zero lin3w58_frzn lin3w58_desc lin3w58_cell
 lin3w58_tight lin3xi3_cell lin3f79_pot lin3xt6_core lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold lin3e126_frz2 lin3e126_foldz lin3xw2_touch
 lin3xw2_wake lin3xw2_tail lin3xw2_fold Individual62 ES_v3 lin3d14_kappa lin3s7_blk lin3c1_entry lin3e51_wake lin3e51_vb lin3e93_frz lin3s3_fdesc
 lin3e136_gap lin3e136_frz lin3e98_frz0 lin3w58_life lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any
 lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0
 lin3e93_sweep lin3e107_frzv List Arith NArith ZArith Bool lin3xw2_kfold ListNotations.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ vmk vend vtrain vfrzN vfrzA.
Definition k1B (p w : nat) (g1 : N) : bool :=
  let e := ladE p w g1 in let L := LpN w in let qz := N.of_nat w in
  (Nat.leb 2 w && Nat.leb (S w) p && N.leb (bneedG p) (g1 + 8 * L) && N.leb (N.of_nat (polyL w) + 12 * qz) (2 * e)
   && (N.leb (e + 12) (3 * L) || (N.leb (3 * L + 5 * qz) e && N.leb (e + 11) (6 * L))) && N.eqb (e mod 2) 1)%bool.
Lemma k1B_ok p w g1 : k1B p w g1 = true ->
  (2 <= w /\ S w <= p) /\ bandR w (N.to_nat (ladE p w g1)) /\ (g1 + 8 * LpN w = ladE p w g1 + bneedG p)%N.
Proof.
  unfold k1B. cbv zeta. intro H. repeat (apply andb_true_iff in H as [H ?]).
  apply Nat.leb_le in H. apply Nat.leb_le in H4. apply N.leb_le in H3, H2. apply N.eqb_eq in H0.
  assert (E : (g1 + 8 * LpN w = ladE p w g1 + bneedG p)%N) by (unfold ladE; lia).
  split; [exact (conj H H4)|]. split; [|exact E]. unfold bandR. pose proof (LpN_eq w) as EL. generalize dependent (ladE p w g1). intros e. intros.
  assert (E4 : N.to_nat e mod 2 = 1) by (change 2 with (N.to_nat 2) at 1; rewrite <- N2Nat.inj_mod, H0; reflexivity).
  generalize dependent (polyL w). intros pol. intros. split; [clear - H2; lia|]. split; [|exact E4].
  apply orb_true_iff in H1 as [H1|H1]; [left; apply N.leb_le in H1; lia|right].
  apply andb_true_iff in H1 as [A B]. apply N.leb_le in A, B. lia.
Qed.
Lemma k1Y_eq p w g1 : k1B p w g1 = true -> (0 <= Z.of_N (6 * LpN (p + 1)) - Z.of_N (8 * LpN w) - 2 * Z.of_N (ladE p w g1) - 20)%Z /\
  Z.to_nat (gapYn w (p + 1) (N.to_nat (ladE p w g1))) = N.to_nat (ladY p w g1).
Proof.
  intro H. destruct (k1B_ok p w g1 H) as ((Hw & Hp) & (B1 & B2 & B3) & _). destruct (deep_L w (p - w)) as (l3 & L1 & L2). replace (w + (p - w)) with p in * by lia.
  pose proof (cwx_fzcl w ltac:(lia)) as C. pose proof (frz_room0 w) as R.
  assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
  pose proof (Lp_ge5 w ltac:(clear - Hw;lia)) as H5.
  pose proof (LpN_eq (p + 1)) as E1. pose proof (LpN_eq w) as E2.
  split; [lia|]. unfold gapYn, ladY, ladR, bnE. lia.
Qed.
Lemma k1_behind p w g1 g r : k1B p w g1 = true ->
  lnxt w (p + 1) (N.to_nat (ladE p w g1)) (N.to_nat g) (p - 1 - w) r = tailO (kM p w g1) w (ladY p w g1) (p + 1) g r.
Proof.
  intro CB. destruct (k1B_ok p w g1 CB) as ((Hw & Hp) & _). destruct (k1Y_eq p w g1 CB) as (_ & EY). unfold kM.
  destruct (Nat.eqb (S w) p) eqn:E.
  - apply Nat.eqb_eq in E. replace (p - 1 - w) with 0 by lia. cbn [lnxt]. unfold lend, tailO. cbn [List.map trainR]. rewrite EY. reflexivity.
  - apply Nat.eqb_neq in E. replace (p - 1 - w) with (S (p - 2 - w)) by lia. cbn [lnxt]. rewrite lbeh_train. unfold tailO.
    rewrite List.map_app, lin3d31_child.trainR_app. cbn [List.map trainR]. unfold tbeh. rewrite EY.
    replace (N.to_nat (ladX p w g1)) with (3 * N.to_nat (ladE p w g1) + 20) by (unfold ladX; lia). reflexivity.
Qed.
Theorem k1_first s p w g1 g2 a : k1B p w g1 = true -> (bnE (p + 1) <= g2)%N -> vfk s (kN p w g1) = Some a ->
  First s (ladO p g1 g2) (ladL p g1 g2) (tailO (kM p w g1) w (ladY p w g1) (p + 1) (g2 - bnE (p + 1))) (tailC (kM p w g1) w (ladY p w g1) (p + 1) (g2 - bnE (p + 1))) a.
Proof.
  intros CB CG HV. destruct (k1B_ok p w g1 CB) as ((Hw & Hp) & HE & Eg). destruct (k1Y_eq p w g1 CB) as (PY & _).
  set (g := (g2 - bnE (p + 1))%N).
  assert (G2 : N.to_nat g2 = Nfz (p + 1) + N.to_nat g) by (unfold g, bnE in *; lia).
  destruct (lin3xw2_fold.tailO_list (kM p w g1) w (ladY p w g1) (p + 1) g) as (Mb & EB & LB).
  set (Mo := fzBL p (N.to_nat g1) ++ fzBL (p + 1) (N.to_nat g2)).
  assert (EO : forall r, ladO p g1 g2 r = Mo *> r) by (intro r; unfold ladO, Mo; rewrite Str_app_assoc, <- !fzB_L; reflexivity).
  assert (LO : ladL p g1 g2 = length Mo) by (unfold ladL, Mo; rewrite length_app; reflexivity).
  rewrite LO, <- LB. destruct (deep_L w (p - 1 - w)) as (l3 & L1 & L2). replace (w + (p - 1 - w)) with (p - 1) in L1 by lia.
  destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  assert (HN : N.to_nat (bneedG p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9).
  { pose proof (fzcl_eq p) as EC. rewrite EF in EC. cbn [rl rtl] in EC.
    pose proof (clO_le (p - 1) (2 * Lp (p - 1) - 2)) as BD. unfold clO in BD. rewrite <- EY in BD. cbn [rl rtl] in BD.
    pose proof (lin3e51_blife.Lp_ge (p - 1)). unfold bneedG. rewrite LpF_eq, LpN_eq. cbn [rl rtl]. lia. }
  assert (ELp : Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
  pose proof (LpN_eq w) as Zw. pose proof (LpN_eq (p - 1)) as Zp. pose proof (Lp_ge5 (p - 1) ltac:(lia)) as H5.
  assert (EX : N.to_nat (kN p w g1) = 3 * N.to_nat (ladE p w g1) + 20 /\ p - 1 - w = 0 \/ N.to_nat (kN p w g1) = 6 * Lp (p - 1) /\ 1 <= p - 1 - w).
  { unfold kN. destruct (Nat.eqb (S w) p) eqn:E; [left; apply Nat.eqb_eq in E|right; apply Nat.eqb_neq in E]; [unfold ladX; (clear - E Hw;lia)|(clear - E Hp Hw Zp;lia)]. }
  apply (vfk_first s (kN p w g1) Y (fun r => [S0]^^(N.to_nat g1) *> fzB (p + 1) ([S0]^^(N.to_nat g2) *> r)) _ _ Mo Mb a EO EB); [| | |lia|exact HV].
  - intro r. unfold ladO, fzB, fzV. rewrite EF. reflexivity.
  - intros D K3 l n r HS. rewrite <- (k1_behind p w g1 g r CB). rewrite G2. destruct EX as [(-> & I0)|(-> & I1)].
    + rewrite I0. cbn [lnxt]. replace (3 * N.to_nat (ladE p w g1) + 20 - 3) with (3 * N.to_nat (ladE p w g1) + 17) by (clear - Hp Hw I0;lia).
      assert (Ep : p - 1 = w) by lia. rewrite Ep in *.
      apply (touch3 w (p + 1) (N.to_nat (ladE p w g1)) (N.to_nat g) Y Hw HE ltac:(lia) EY (N.to_nat g1)); [lia|exact HS].
    + set (i := p - 2 - w). assert (Ei : p - 1 - w = S i) by (unfold i; (clear - Hw I1;lia)). rewrite Ei. cbn [lnxt].
      assert (E2 : S (w + i) = p - 1) by (unfold i; (clear - Ei Hw I1 i;lia)). rewrite <- E2.
      apply (wake_touchL w (p + 1) (N.to_nat (ladE p w g1)) (N.to_nat g) Hw HE i Y ltac:(lia) ltac:(rewrite E2; exact EY) (N.to_nat g1)); [|exact HS].
      assert (EL : Lp (p - 1) = 4 * Lp (w + i) + 1) by (rewrite <- E2; reflexivity).
      rewrite E2. pose proof (lin3xs8_lad.grow_i w Hw i) as GI. unfold lin3xs8_lad.E. clear - Eg HN Zw EL GI E2 Ei. clear - E2 EL Eg Ei GI HN Zw i;lia.
  - unfold Mo. rewrite length_app, G2, (word_cells (p + 1) (N.to_nat g) ltac:(lia)), LB. unfold tailC.
    pose proof (frz_room0 w) as F2. pose proof (LpN_eq (p + 1)) as Z2.
    assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
    assert (BD : rl (T1 :: fzr p) <= 9 * p + 13).
    { pose proof (clO_le p (2 * Lp p - 1)) as BD. unfold clO in BD. rewrite <- fzr_eq in BD. cbn [rl rtl] in *. lia. }
    assert (PB : 9 * w + 13 <= N.to_nat (ladE p w g1)).
    { destruct HE as (B1 & _). unfold polyL in B1. assert (5 * w + 8 <= mf w) by (unfold mf; (clear; nia)). lia. }
    destruct HE as (_ & HE & _). pose proof (lin3e51_blife.Lp_ge (p - 1)) as LG.
    unfold ladY, ladR, bnE in *. unfold fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *.
    generalize dependent (ladE p w g1). intros e. intros. generalize dependent (N.to_nat (kN p w g1)). intros.
    clear EB EO HV CB EY EF. clear LO LB. clearbody g. destruct EX as [(EX & I0)|(EX & I0)]; [assert (l3 = 0) by (replace (p - 1) with w in L1 by (clear - Hp Hw I0; lia); (clear - Hp Hw I0 L1; lia))|]; (first [clear - BD EL ELp EX Eg F2 H HE HN Hw I0 L1 L2 LG PB PY Z2 Zp Zw; lia | clear - BD EL ELp EX Eg F2 H HN Hw I0 L1 LG PB Z2 Zp Zw; lia | clear - BD EL ELp EX Eg F2 HE HN I0 L1 L2 PB PY Z2 Zp Zw; lia | lia]).
Qed.
End lin3xw8_kfold.

Module lin3xw2_room.
(* The short word with too little room, the names of both sides.  X = 4^PK, p = 2 PK + 2, b = true: register on K1, need bneedG p (128/3 X^2);  b = false: on KE, need bnE p (512/3 X^2).
   needB, topB, testB : the need, the top rung and the test of side b;  short_d : what is missing;  unitB : the unit of X^2 on side b.  The reading itself is lin3xx5_room.rung_readm. *)
Import lin3e221_loop lin3m2_ahalf lin3b1_jump lin3e0_fastphi lin3e213_pair lin3e222_pair lin3e35_kap lin3e707_train lin3f10_guard lin3e213_train
 lin3e216_room lin3e707_token lin3e707_cost lin3e223_place lin3e20_zone lin3e51_wakef lin3e17_law lin3e93_sweep.
Local Opaque p4.
Definition needB (b : bool) p : N := if b then lin3e126_foldz.bneedG p else lin3v07_zero.bnE p.
Definition topB (b : bool) p : nat := if b then p-1 else p.
Definition testB (b : bool) p w (g : N) : bool := if b then lin3xw8_kfold.k1B p w g else lin3xw8_fold.kwB p w g.
Definition short_d ka b (rest : nat) : Z := (Z.of_N (needB b (2*PK ka+2))-Z.of_nat rest)%Z.
Definition unitB (b:bool) : Z := if b then 1 else 4.
End lin3xw2_room.
