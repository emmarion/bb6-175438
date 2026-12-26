(* lin3xw8_fold (lin3xw8, 2026-12-25): THE KE LADDER AS A FOLD OF BOTH WORDS, ANY ODD e (inner residue 1 or 3), small register at any level w <= p, both head digits, StepB.
   kw_motion is lin3xw2_fold.ke_motion with the test kwB (e odd) in place of keB (e = 3 mod 4); the numbers keE keX keR keY keZ keM are lin3xw2_fold's.
   w = p is the collision cell (lin3xi3_cell.coll_motion for e = 3 mod 4).  No level, no route, no register margin.  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3e111_marg lin3d31_child lin3e106_cons lin3e136_gap lin3xi3_cell.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3c2_coll lin3e15_psi lin3e17_any lin3e82_tok lin3e88_dec lin3e90_dig.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3k_phi lin3c1_entry lin3c3_marker lin3d25_train lin3e0_fastphi lin3e17_val lin3e82_word lin3e50_btrain lin3e51_wake lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e111_conv lin3e93_frz lin3e98_frz0 lin3e93_sweep.
From L3 Require Import lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter.
From L3 Require Import lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3w58_tight lin3xi3_cell lin3f79_pot lin3xt6_core lin3xs8_lad lin3xs8_ladcell lin3xs8_ladfold.
From L3 Require lin3f79_base.
From L3 Require Import lin3xw2_touch lin3xw2_tail.
From L3 Require Import lin3xw2_fold lin3xw8_life lin3xw8_lad.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  split; [lia|]. unfold gapYn, keY, keR, bnE. lia.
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
    refine (touchLR w (p + 1) (N.to_nat (keE p w g1)) (N.to_nat g) (p - w) (fzr p) Hw HE ltac:(lia) _ (N.to_nat g1) _ D K l n r HS).
    + replace (w + (p - w)) with p by lia. apply fzr_eq.
    + replace (w + (p - w)) with p by lia. pose proof (frz_room0 p). unfold E. replace (w + (p - w)) with p by lia. pose proof (LpN_eq w). unfold bnE in Eg. lia.
  - unfold Mo. rewrite length_app, G2, (word_cells (p + 1) (N.to_nat g) ltac:(lia)), LB. unfold tailC.
    pose proof (frz_room0 p) as F1. pose proof (frz_room0 w) as F2. pose proof (LpN_eq w) as Z1. pose proof (LpN_eq (p + 1)) as Z2. pose proof (LpN_eq p) as Z3.
    assert (EL : Lp (p + 1) = 4 * Lp p + 1) by (replace (p + 1) with (S p) by lia; reflexivity).
    destruct HE as (_ & HE & _). rewrite EX.
    assert (LF : lfst w (N.to_nat (keE p w g1)) (p - w) = 3 * N.to_nat (keE p w g1) + 20 /\ l3 = 0 \/ lfst w (N.to_nat (keE p w g1)) (p - w) = 6 * Lp p).
    { destruct (p - w) as [|j] eqn:Ej; [left; replace p with w in L1 by lia; cbn [lfst]; lia|right; cbn [lfst]; replace (w + S j) with p by lia; reflexivity]. }
    unfold keY, keR, bnE in *. unfold fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *.
    generalize dependent (keE p w g1). intros e. intros. clear EB EO HV CB. lia.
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
