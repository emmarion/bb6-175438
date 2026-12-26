From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b1_jump lin3c1_entry lin3c3_marker lin3e0_fastphi lin3e105_skel lin3e106_cons lin3e107_cfold lin3e111_conv lin3e126_foldz lin3e136_frz lin3e17_val lin3e51_wakef lin3e683_rank lin3e758_atom lin3e758_cash lin3e758_cost lin3e758_floor lin3e758_ice lin3e758_width lin3e82_word lin3e93_frz lin3e93_sweep lin3e98_frz0 lin3i03_meter lin3k_phi lin3r_round lin3r_rules lin3s7_blk lin3v07_zero lin3w58_cell lin3w58_desc lin3w58_frzn lin3w58_life.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e107_cfold lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain lin3e111_marg.BQ.
Local Transparent vtrain.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
From L3 Require Import lin3e82_word lin3e126_foldz lin3e111_conv lin3e758_cash lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
From Coq Require Import Bool.
From L3 Require Import lin3r_round lin3b1_jump lin3e93_frz lin3e107_cfold lin3k_phi lin3c1_entry lin3e98_frz0 lin3e136_frz lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e111_marg.BQ p4 vmk vtrain vend.
Local Open Scope nat_scope.
From L3 Require Import lin3xs8_lad lin3xs8_ladcell.
From L3 Require lin3w58_tight lin3e51_blife.
Local Open Scope nat_scope.
(* lin3xs8_ladfold (gen_lad.py from lin3w58_tight.v): the fold of the two words when the short one has too little room, small register at any level w <= p - 2.  With E = g1 + 8 L_w - need: 2 L_w <= need - g1 <= 8 L_w up to O(w).  No level, no route, no register margin. *)
Lemma deep_L w i : exists x, Lp (w + i) = Lp w + x /\ i <= x.
Proof. induction i as [|i (x & E & I)]; [exists 0; rewrite Nat.add_0_r; lia|]. exists (4 * Lp (w + i) + 1 - Lp w). replace (w + S i) with (S (w + i)) by lia. cbn [Lp]. pose proof (lin3e51_blife.Lp_ge (w + i)). lia. Qed.
Lemma hsL_len w i : length (flat_map (fun h => lin3c3_marker.mk6 ++ [S0]^^(N.to_nat h)) (hsL w i)) = tlenN (hsL w i).
Proof. induction (hsL w i) as [|h t IH]; [reflexivity|]. cbn [flat_map tlenN]. rewrite !length_app, lpow_length, IH. change (length lin3c3_marker.mk6) with 6. cbn [length]. lia. Qed.
Definition ladE (p w : nat) (g1 : N) : N := (g1 + 8 * LpN w - bneedG p)%N.
Definition ladX (p w : nat) (g1 : N) : N := (3 * ladE p w g1 + 20)%N.
Definition ladR (p w : nat) (g1 : N) : N := (6 * LpN (p + 1) - 8 * LpN w - 2 * ladE p w g1 - 20)%N.
Definition ladY (p w : nat) (g1 : N) : N := (bnE w + ladR p w g1)%N.
Definition ladB (p w : nat) (g1 : N) : bool :=
  let e := ladE p w g1 in let L := LpN w in let qz := N.of_nat w in
  (Nat.leb 2 w && Nat.leb (w + 2) p && N.leb (bneedG p) (g1 + 8 * L) && N.leb (N.of_nat (polyL w) + 12 * qz) (2 * e)
   && (N.leb (e + 12) (3 * L) || (N.leb (3 * L + 5 * qz) e && N.leb (e + 11) (6 * L))) && N.eqb (e mod 4) 3)%bool.
Lemma ladB_ok p w g1 : ladB p w g1 = true ->
  (2 <= w /\ w + 2 <= p) /\ bandE w (N.to_nat (ladE p w g1)) /\ (g1 + 8 * LpN w = ladE p w g1 + bneedG p)%N.
Proof.
  unfold ladB. cbv zeta. intro H. repeat (apply andb_true_iff in H as [H ?]).
  apply Nat.leb_le in H. apply Nat.leb_le in H4. apply N.leb_le in H3, H2. apply N.eqb_eq in H0.
  assert (E : (g1 + 8 * LpN w = ladE p w g1 + bneedG p)%N) by (unfold ladE; lia).
  split; [exact (conj H H4)|]. split; [|exact E]. unfold bandE. pose proof (LpN_eq w) as EL. generalize dependent (ladE p w g1). intros e. intros.
  assert (E4 : N.to_nat e mod 4 = 3) by (change 4 with (N.to_nat 4) at 1; rewrite <- N2Nat.inj_mod, H0; reflexivity).
  generalize dependent (polyL w). intros pol. intros. split; [clear - H2; lia|]. split; [|exact E4].
  apply orb_true_iff in H1 as [H1|H1]; [left; apply N.leb_le in H1; lia|right].
  apply andb_true_iff in H1 as [A B]. apply N.leb_le in A, B. lia.
Qed.
Lemma ladY_eq p w g1 : ladB p w g1 = true -> (0 <= Z.of_N (6 * LpN (p + 1)) - Z.of_N (8 * LpN w) - 2 * Z.of_N (ladE p w g1) - 20)%Z /\
  Z.to_nat (gapYn w (p + 1) (N.to_nat (ladE p w g1))) = N.to_nat (ladY p w g1).
Proof.
  intro H. destruct (ladB_ok p w g1 H) as ((Hw & Hp) & (B1 & B2 & B3) & _). destruct (deep_L w (p - 2 - w)) as (l3 & L1 & L2). replace (w + (p - 2 - w)) with (p - 2) in * by lia.
  pose proof (lin3w58_tight.cwx_fzcl w ltac:(lia)) as C. pose proof (frz_room0 w) as R.
  assert (EL : Lp (p + 1) = 64 * Lp (p - 2) + 21) by (replace (p + 1) with (S (S (S (p - 2)))) by lia; cbn [Lp]; lia).
  pose proof (Lp_ge5 w ltac:(lia)) as H5.
  pose proof (LpN_eq (p + 1)) as E1. pose proof (LpN_eq w) as E2.
  split; [lia|]. unfold gapYn, ladY, ladR, bnE. lia.
Qed.
Definition vlad (s : sst) (p w : nat) (g1 g2 : N) : option sst :=
  if (ladB p w g1 && N.leb (bnE (p + 1)) g2)%bool then
  match vwakeT s p with None => None | Some a0 =>
  match vtrain a0 (hsL w (p - 2 - w)) with None => None | Some a =>
  match vmk a (ladX p w g1) with None => None | Some b =>
  match vfrzN b w (ladY p w g1) with None => None | Some c =>
  match vtrain c (dtsN w) with None => None | Some d =>
  match vend d false (ladR p w g1) with None => None | Some u =>
  match vtrain u (dtsN (p + 1)) with None => None | Some v =>
    vend v false (g2 - bnE (p + 1)) end end end end end end end
  else None.
Definition ladO (p : nat) (g1 g2 : N) (r : side) : side := fzB p ([S0]^^(N.to_nat g1) *> fzB (p + 1) ([S0]^^(N.to_nat g2) *> r)).
Definition ladL (p : nat) (g1 g2 : N) : nat := length (fzBL p (N.to_nat g1)) + length (fzBL (p + 1) (N.to_nat g2)).
Theorem lad_motion s p w g1 g2 t : vlad s p w g1 g2 = Some t -> StepM s (ladO p g1 g2) (ladL p g1 g2) t.
Proof.
  unfold vlad. intro H.
  destruct (ladB p w g1 && N.leb (bnE (p + 1)) g2)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CG]. apply N.leb_le in CG.
  destruct (vwakeT s p) as [a0|] eqn:E1; [|discriminate]. destruct (vtrain a0 _) as [a|] eqn:E0; [|discriminate]. destruct (vmk a _) as [b|] eqn:E2; [|discriminate].
  destruct (vfrzN b _ _) as [c|] eqn:E3; [|discriminate]. destruct (vtrain c _) as [d|] eqn:E4; [|discriminate].
  destruct (vend d _ _) as [u|] eqn:E5; [|discriminate]. destruct (vtrain u _) as [v|] eqn:E6; [|discriminate].
  destruct (ladB_ok p w g1 CB) as ((Hw & Hp) & HE & Eg). destruct (ladY_eq p w g1 CB) as (_ & EY).
  set (e := N.to_nat (ladE p w g1)) in *.
  assert (EX : N.to_nat (ladX p w g1) = 3 * e + 20) by (unfold ladX, e; lia).
  set (g := N.to_nat (g2 - bnE (p + 1))).
  assert (G2 : N.to_nat g2 = Nfz (p + 1) + g) by (unfold g, bnE in *; lia).
  assert (ER : ladR p w g1 = (ladY p w g1 - bnE w)%N) by (unfold ladY; lia).
  pose proof (StepOKC_trans c _ _ d _ _ u (vtrainC_ok (dtsN w) c d E4) (vendC_ok d false (ladR p w g1) u E5)) as S1.
  pose proof (StepOKC_trans u _ _ v _ _ t (vtrainC_ok (dtsN (p + 1)) u v E6) (vendC_ok v false (g2 - bnE (p + 1)) t H)) as S2.
  assert (OA : forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep u W' G' /\
     cfgS s W l n ([S0]^^(N.to_nat G) *> ladO p g1 g2 r) -[tm]->* cfgS u W' l n' ([S0]^^(N.to_nat G') *> fbehind (p + 1) g r) /\
     n' + clS u W' + N.to_nat G' + length (fbL (p + 1) g) = n + clS s W + N.to_nat G + ladL p g1 g2).
  { intros W G HR l n r.
    destruct (vwakeL_ok s p w (p - 2 - w) e (N.to_nat g1) g a0 Hw ltac:(lia) E1 HE ltac:(unfold e; lia) W G HR l n r) as (W0 & G0 & n0 & HR0 & R0 & Q0).
    destruct (vtrainC_ok (hsL w (p - 2 - w)) a0 a E0 W0 G0 HR0 l n0 (tbeh w (p + 1) e g r)) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    rewrite lbeh_train in R0. unfold lbehL in Q0. rewrite length_app, hsL_len in Q0.
    destruct (StepOKC_mk a _ b E2 W1 G1 HR1 l n1 (fzB w ([S0]^^(N.to_nat (ladY p w g1)) *> fbehind (p + 1) g r))) as (W2 & G2' & n2 & HR2 & R2 & Q2).
    destruct (vfrzN_ok b _ _ c E3 W2 G2' HR2 l n2 (fbehind (p + 1) g r)) as (W3 & G3 & n3 & HR3 & R3 & Q3).
    destruct (S1 W3 G3 HR3 l n3 (fbehind (p + 1) g r)) as (W4 & G4 & n4 & HR4 & R4 & Q4).
    exists W4, G4, n4. split; [exact HR4|]. split.
    - unfold ladO. rewrite G2. eapply evstep_trans; [exact R0|]. eapply evstep_trans; [exact R1|]. unfold tbeh. rewrite EY. rewrite EX in R2.
      eapply evstep_trans; [exact R2|]. eapply evstep_trans; [exact R3|]. rewrite <- ER. exact R4.
    - unfold tfarL, tbehL in Q0. rewrite !length_app, lpow_length in Q0. rewrite EY in Q0. rewrite <- ER in Q3. rewrite fbL_len in Q3.
      unfold ladL. rewrite G2. change (length lin3c3_marker.mk6) with 6 in Q0. change (length (endc false)) with 14 in Q4. cbn [length] in Q0. lia. }
  assert (OK : StepOKC s (ladO p g1 g2) (ladL p g1 g2) t).
  { intros W G HR l n r. destruct (OA W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    destruct (S2 W1 G1 HR1 l n1 r) as (W2 & G2' & n2 & HR2 & R2 & Q2). exists W2, G2', n2. split; [exact HR2|]. split.
    - eapply evstep_trans; [exact R1|]. unfold fbehind. rewrite <- dts_dtsN. exact R2.
    - rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. unfold g in Q1. lia. }
  split; [exact OK|]. intro A.
  assert (U : valid u). { destruct A as (W & G & R). destruct (OA W G R 0inf 0 0inf) as (W1 & G1 & n1 & HR1 & _). exists W1, G1. exact HR1. }
  pose proof (train_rank _ _ _ E6) as T6. rewrite dtsN_length in T6. pose proof (train_rank _ _ _ E4) as T4.
  pose proof (end_rank _ _ _ _ H) as T7. pose proof (end_rank _ _ _ _ E5) as T5. pose proof (marker_rank _ _ _ E2) as T2.
  assert (T3 : rank b <= rank c).
  { clear -E3. destruct b as [[[k hd] q] I]. unfold vfrzN in E3. destruct k; try discriminate E3. destruct hd as [|x [|y hd]]; price_branches E3. }
  assert (WK : rank s <= rank a /\ canStart s).
  { pose proof (train_rank _ _ _ E0) as TA. enough (rank s <= rank a0 /\ canStart s) by (split; [lia|tauto]). clear -E1. destruct s as [[[k hd] q] I]. unfold vwakeT in E1. destruct k; try discriminate E1.
    destruct (Nat.even (bres I)); [|discriminate]. unfold frz2F in E1. split.
    - destruct hd as [|x [|y hd]]; price_branches E1.
    - destruct hd as [|x [|y hd]]; lower_cases E1. }
  destruct WK as (WK & FL).
  assert (WP : (Z.of_nat (ladL p g1 g2) <= 68 * p4 (p + 1) + Z.of_N (g2 - bnE (p + 1)))%Z).
  { pose proof (lin3e758_width.cell_rate p) as C1. pose proof (lin3e758_width.cell_rate (p + 1)) as C2. pose proof (lin3e758_width.cell_rate w) as C3.
    assert (P1 : p4 (p + 1) = (4 * p4 p)%Z) by (replace (p + 1) with (S p) by lia; apply lin3e105_skel.p4S'). pose proof (p4_pos p) as P0.
    pose proof (frz_room0 (p + 1)) as HN. pose proof (lin3e106_cons.rl_fz p) as HF.
    assert (Hg1 : N.to_nat g1 <= 8 * Lp p + 4 * p + 12).
    { destruct HE as (_ & HE & _). pose proof (LpN_eq w). pose proof (LpN_eq (p - 1)). unfold bneedG in Eg. rewrite lin3e0_fastphi.LpF_eq in Eg.
      assert (Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
      destruct (deep_L w (p - 2 - w)) as (l3 & L1 & L2). replace (w + (p - 2 - w)) with (p - 2) in * by lia.
      assert (Lp (p - 1) = 4 * Lp (p - 2) + 1) by (replace (p - 1) with (S (p - 2)) by lia; reflexivity). assert (Ee : N.of_nat e = ladE p w g1) by (unfold e; apply N2Nat.id). clearbody e. lia. }
    unfold ladL, fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *. unfold bnE in *. lia. }
  exact (frozen_cost s (p + 1) (g2 - bnE (p + 1))%N _ v t A FL ltac:(lia) ltac:(lia) ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U E6) H) WP).
Qed.
