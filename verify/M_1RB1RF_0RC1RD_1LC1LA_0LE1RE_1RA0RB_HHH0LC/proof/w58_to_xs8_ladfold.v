(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb e105_to_e107_skel e111_to_e612_bound e126_to_e402_gate
 e12_to_e17_bval e131_to_e197_turn e131_to_f44_vnil e138_to_e758_atom e51_to_e111_item e51_to_e93_frz e683_to_e758_ice e741_to_v11_wordall
 e77_to_perf_ta e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res e93_to_e612_life e98_to_e240_wake v07_to_xb8_zeron v07_to_xs8_lad.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3w58_tight.
Import lin3r_rules lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e82_word lin3e126_foldz lin3e111_conv lin3e758_cash lin3e758_atom
 lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3r_round lin3b1_jump lin3e93_frz lin3e107_cfold lin3k_phi
 lin3c1_entry lin3e98_frz0 lin3e136_frz lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX lin3e131_foldw.frz1F lin3e111_marg.BQ p4 vmk vtrain vend.
Definition tightE (p : nat) (g1 : N) : N := (g1 + 8 * LpN (p - 2) - bneedG p)%N.
Definition tightX (p : nat) (g1 : N) : N := (3 * tightE p g1 + 20)%N.
Definition tightR (p : nat) (g1 : N) : N := (6 * LpN (p + 1) - 8 * LpN (p - 2) - 2 * tightE p g1 - 20)%N.
Definition tightY (p : nat) (g1 : N) : N := (bnE (p - 2) + tightR p g1)%N.
Definition tightB (p : nat) (g1 : N) : bool :=
  let e := tightE p g1 in let L := LpN (p - 2) in let qz := N.of_nat (p - 2) in
  (Nat.leb 4 p && N.leb (bneedG p) (g1 + 8 * L) && N.leb (N.of_nat (polyL (p - 2)) + 12 * qz) (2 * e)
   && (N.leb (e + 12) (3 * L) || (N.leb (3 * L + 5 * qz) e && N.leb (e + 11) (6 * L))) && N.eqb (e mod 4) 3)%bool.
Lemma tightB_ok p g1 : tightB p g1 = true ->
  4 <= p /\ bandE (p - 2) (N.to_nat (tightE p g1)) /\ (g1 + 8 * LpN (p - 2) = tightE p g1 + bneedG p)%N.
Proof.
  unfold tightB. cbv zeta. intro H. repeat (apply andb_true_iff in H as [H ?]).
  apply Nat.leb_le in H. apply N.leb_le in H3, H2. apply N.eqb_eq in H0.
  assert (E : (g1 + 8 * LpN (p - 2) = tightE p g1 + bneedG p)%N) by (unfold tightE; lia).
  split; [exact H|]. split; [|exact E]. unfold bandE. pose proof (LpN_eq (p - 2)) as EL. generalize dependent (tightE p g1). intros e. intros.
  assert (E4 : N.to_nat e mod 4 = 3) by (change 4 with (N.to_nat 4) at 1; rewrite <- N2Nat.inj_mod, H0; reflexivity).
  generalize dependent (polyL (p - 2)). intros pol. intros. split; [clear - H2; lia|]. split; [|exact E4].
  apply orb_true_iff in H1 as [H1|H1]; [left; apply N.leb_le in H1; lia|right].
  apply andb_true_iff in H1 as [A B]. apply N.leb_le in A, B. lia.
Qed.
Lemma cwx_fzcl q : 1 <= q -> (cwx (S q) = Z.of_nat (rl (Tp :: T1 :: fzr q)) - 6 * Z.of_nat q - 10)%Z.
Proof.
  intro Hq. pose proof (Lp_ge5 q Hq) as H5. rewrite fzr_eq.
  assert (E0 : enc (phiO q (2 * Lp q - 1)) = regP [0] (blk q (Lp q - 2))).
  { unfold phiO. replace (2 * Lp q - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp q - 1 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp q - 1 - Lp q - 1) with (Lp q - 2) by lia. reflexivity. }
  rewrite E0. pose proof (rl_regP [0] (blk q (Lp q - 2)) eq_refl) as C0. rewrite blk_len in C0. cbn [hc] in C0. rewrite C0.
  unfold cwx. cbn [blk Lp].
  replace (4 * Lp q + 1 - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (4 * Lp q + 1 - 1 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (4 * Lp q + 1 - 1 <=? 2 * Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (4 * Lp q + 1 - 1 =? 2 * Lp q + 1) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (4 * Lp q + 1 - 1 <=? 3 * Lp q + 1) with false by (symmetry; apply Nat.leb_gt; lia).
  match goal with |- context [blk q ?x] => replace x with (Lp q - 2) by lia end.
  cbn [lin3s7_blk.cellsW]. change (lin3s7_blk.ccl pA) with 1%N. lia.
Qed.
Lemma tightY_eq p g1 : tightB p g1 = true -> (0 <= Z.of_N (6 * LpN (p + 1)) - Z.of_N (8 * LpN (p - 2)) - 2 * Z.of_N (tightE p g1) - 20)%Z /\
  Z.to_nat (gapYn (p - 2) (p + 1) (N.to_nat (tightE p g1))) = N.to_nat (tightY p g1).
Proof.
  intro H. destruct (tightB_ok p g1 H) as (Hp & (B1 & B2 & B3) & _).
  pose proof (cwx_fzcl (p - 2) ltac:(lia)) as C. pose proof (frz_room0 (p - 2)) as R.
  assert (EL : Lp (p + 1) = 64 * Lp (p - 2) + 21) by (replace (p + 1) with (S (S (S (p - 2)))) by lia; cbn [Lp]; lia).
  pose proof (Lp_ge5 (p - 2) ltac:(lia)) as H5.
  pose proof (LpN_eq (p + 1)) as E1. pose proof (LpN_eq (p - 2)) as E2.
  split; [lia|]. unfold gapYn, tightY, tightR, bnE. lia.
Qed.
Definition vtight (s : sst) (p : nat) (g1 g2 : N) : option sst :=
  if (tightB p g1 && N.leb (bnE (p + 1)) g2)%bool then
  match vwakeT s p with None => None | Some a =>
  match vmk a (tightX p g1) with None => None | Some b =>
  match vfrzN b (p - 2) (tightY p g1) with None => None | Some c =>
  match vtrain c (dtsN (p - 2)) with None => None | Some d =>
  match vend d false (tightR p g1) with None => None | Some u =>
  match vtrain u (dtsN (p + 1)) with None => None | Some v =>
    vend v false (g2 - bnE (p + 1)) end end end end end end
  else None.
Definition tightO (p : nat) (g1 g2 : N) (r : side) : side := fzB p ([S0]^^(N.to_nat g1) *> fzB (p + 1) ([S0]^^(N.to_nat g2) *> r)).
Definition tightL (p : nat) (g1 g2 : N) : nat := length (fzBL p (N.to_nat g1)) + length (fzBL (p + 1) (N.to_nat g2)).
Theorem tight_motion s p g1 g2 t : vtight s p g1 g2 = Some t -> StepM s (tightO p g1 g2) (tightL p g1 g2) t.
Proof.
  unfold vtight. intro H.
  destruct (tightB p g1 && N.leb (bnE (p + 1)) g2)%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CG]. apply N.leb_le in CG.
  destruct (vwakeT s p) as [a|] eqn:E1; [|discriminate]. destruct (vmk a _) as [b|] eqn:E2; [|discriminate].
  destruct (vfrzN b _ _) as [c|] eqn:E3; [|discriminate]. destruct (vtrain c _) as [d|] eqn:E4; [|discriminate].
  destruct (vend d _ _) as [u|] eqn:E5; [|discriminate]. destruct (vtrain u _) as [v|] eqn:E6; [|discriminate].
  destruct (tightB_ok p g1 CB) as (Hp & HE & Eg). destruct (tightY_eq p g1 CB) as (_ & EY).
  set (e := N.to_nat (tightE p g1)) in *.
  assert (EX : N.to_nat (tightX p g1) = 3 * e + 20) by (unfold tightX, e; lia).
  set (g := N.to_nat (g2 - bnE (p + 1))).
  assert (G2 : N.to_nat g2 = Nfz (p + 1) + g) by (unfold g, bnE in *; (clear - CG;lia)).
  assert (ER : tightR p g1 = (tightY p g1 - bnE (p - 2))%N) by (unfold tightY; lia).
  pose proof (StepOKC_trans c _ _ d _ _ u (vtrainC_ok (dtsN (p - 2)) c d E4) (vendC_ok d false (tightR p g1) u E5)) as S1.
  pose proof (StepOKC_trans u _ _ v _ _ t (vtrainC_ok (dtsN (p + 1)) u v E6) (vendC_ok v false (g2 - bnE (p + 1)) t H)) as S2.
  assert (OA : forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep u W' G' /\
     cfgS s W l n ([S0]^^(N.to_nat G) *> tightO p g1 g2 r) -[tm]->* cfgS u W' l n' ([S0]^^(N.to_nat G') *> fbehind (p + 1) g r) /\
     n' + clS u W' + N.to_nat G' + length (fbL (p + 1) g) = n + clS s W + N.to_nat G + tightL p g1 g2).
  { intros W G HR l n r.
    destruct (vwakeT_ok s p e (N.to_nat g1) g a Hp E1 HE ltac:(unfold e; lia) W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    destruct (StepOKC_mk a _ b E2 W1 G1 HR1 l n1 (fzB (p - 2) ([S0]^^(N.to_nat (tightY p g1)) *> fbehind (p + 1) g r))) as (W2 & G2' & n2 & HR2 & R2 & Q2).
    destruct (vfrzN_ok b _ _ c E3 W2 G2' HR2 l n2 (fbehind (p + 1) g r)) as (W3 & G3 & n3 & HR3 & R3 & Q3).
    destruct (S1 W3 G3 HR3 l n3 (fbehind (p + 1) g r)) as (W4 & G4 & n4 & HR4 & R4 & Q4).
    exists W4, G4, n4. split; [exact HR4|]. split.
    - unfold tightO. rewrite G2. eapply evstep_trans; [exact R1|]. unfold tbeh. rewrite EY. rewrite EX in R2.
      eapply evstep_trans; [exact R2|]. eapply evstep_trans; [exact R3|]. rewrite <- ER. exact R4.
    - unfold tfarL, tbehL in Q1. rewrite !length_app, lpow_length in Q1. rewrite EY in Q1. rewrite <- ER in Q3. rewrite fbL_len in Q3.
      unfold tightL. rewrite G2. change (length lin3c3_marker.mk6) with 6 in Q1. change (length (endc false)) with 14 in Q4. cbn [length] in Q1. clear - EX Q1 Q2 Q3 Q4 e g;lia. }
  assert (OK : StepOKC s (tightO p g1 g2) (tightL p g1 g2) t).
  { intros W G HR l n r. destruct (OA W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    destruct (S2 W1 G1 HR1 l n1 r) as (W2 & G2' & n2 & HR2 & R2 & Q2). exists W2, G2', n2. split; [exact HR2|]. split.
    - eapply evstep_trans; [exact R1|]. unfold fbehind. rewrite <- dts_dtsN. exact R2.
    - rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. unfold g in Q1. clear - Q1 Q2;lia. }
  split; [exact OK|]. intro A.
  assert (U : valid u). { destruct A as (W & G & R). destruct (OA W G R 0inf 0 0inf) as (W1 & G1 & n1 & HR1 & _). exists W1, G1. exact HR1. }
  pose proof (train_rank _ _ _ E6) as T6. rewrite dtsN_length in T6. pose proof (train_rank _ _ _ E4) as T4.
  pose proof (end_rank _ _ _ _ H) as T7. pose proof (end_rank _ _ _ _ E5) as T5. pose proof (marker_rank _ _ _ E2) as T2.
  assert (T3 : rank b <= rank c).
  { clear -E3. destruct b as [[[k hd] q] I]. unfold vfrzN in E3. destruct k; try discriminate E3. destruct hd as [|x [|y hd]]; price_branches E3. }
  assert (WK : rank s <= rank a /\ canStart s).
  { clear -E1. destruct s as [[[k hd] q] I]. unfold vwakeT in E1. destruct k; try discriminate E1.
    destruct (Nat.even (bres I)); [|discriminate]. unfold frz2F in E1. split.
    - destruct hd as [|x [|y hd]]; price_branches E1.
    - destruct hd as [|x [|y hd]]; lower_cases E1. }
  destruct WK as (WK & FL).
  assert (WP : (Z.of_nat (tightL p g1 g2) <= 68 * p4 (p + 1) + Z.of_N (g2 - bnE (p + 1)))%Z).
  { pose proof (lin3e758_width.cell_rate p) as C1. pose proof (lin3e758_width.cell_rate (p + 1)) as C2. pose proof (lin3e758_width.cell_rate (p - 2)) as C3.
    assert (P1 : p4 (p + 1) = (4 * p4 p)%Z) by (replace (p + 1) with (S p) by lia; apply lin3e105_skel.p4S'). pose proof (p4_pos p) as P0.
    pose proof (frz_room0 (p + 1)) as HN. pose proof (lin3e106_cons.rl_fz p) as HF.
    assert (Hg1 : N.to_nat g1 <= 8 * Lp p + 4 * p + 12).
    { destruct HE as (_ & HE & _). pose proof (LpN_eq (p - 2)). pose proof (LpN_eq (p - 1)). unfold bneedG in Eg. rewrite lin3e0_fastphi.LpF_eq in Eg.
      assert (Lp p = 16 * Lp (p - 2) + 5) by (replace p with (S (S (p - 2))) at 1 by (clear - Eg H0 HE Hp e;lia); cbn [Lp]; (clear;lia)).
      assert (Lp (p - 1) = 4 * Lp (p - 2) + 1) by (replace (p - 1) with (S (p - 2)) by (clear - Eg H0 HE Hp e;lia); reflexivity). assert (Ee : N.of_nat e = tightE p g1) by (unfold e; apply N2Nat.id). clearbody e. clear - Ee Eg H0 H1 H2 H3 HE HF Hp;lia. }
    unfold tightL, fzBL. rewrite !length_app, !flat_len, !lpow_length. cbn [length rl rtl] in *. unfold bnE in *. clear - C1 C2 G2 HF HN Hg1 Hp P1 g;lia. }
  exact (frozen_cost s (p + 1) (g2 - bnE (p + 1))%N _ v t A FL ltac:(clear - Hp T2 T3 T4 T5 T6 WK;lia) ltac:(clear - T7;lia) ltac:(clear - T5 T6 T7;lia) (end_atom _ _ _ _ (train_paid _ _ _ U E6) H) WP).
Qed.
End lin3w58_tight.

Module lin3w58_band.
Import lin3e0_fastphi lin3e51_wakef lin3e105_skel lin3e111_marg lin3e123_tg lin3e82_word lin3e126_foldz lin3b1_jump lin3k_phi lin3c1_entry
 lin3w58_life lin3w58_desc lin3w58_tight lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX lin3e131_foldw.frz1F BQ p4 vmk vtrain vend.
Lemma Ew_m4 w : (lin3e17_any.Ew w mod 4 = 0)%Z.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [lin3e17_any.Ew].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  set (a := (4 ^ Z.of_nat (length w))%Z). set (b := lin3e17_any.edg x). set (c := lin3e17_any.Ew w) in *. clearbody a b c.
  replace (b * (4 * a) + c)%Z with (c + b * a * 4)%Z by ring. rewrite Z.mod_add by lia. exact IH.
Qed.
Lemma fzcl_form p : 1 <= p -> exists w, (Z.of_nat (fzcl p) = 4 * Z.of_nat p + 3 * Z.of_nat (Lp p) + 5 - lin3e17_any.Ew w)%Z /\
  6 * p + 11 <= fzcl p <= 9 * p + 11.
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5. exists (blk p (Lp p - 2)). rewrite lin3e51_wakef.fzcl_eq, fzr_eq.
  assert (E0 : enc (phiO p (2 * Lp p - 1)) = regP [0] (blk p (Lp p - 2))).
  { unfold phiO. replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia. reflexivity. }
  rewrite E0. pose proof (rl_regP [0] (blk p (Lp p - 2)) eq_refl) as C0. rewrite blk_len in C0. cbn [hc] in C0. rewrite C0.
  pose proof (ew_blk p (Lp p - 2) ltac:(lia)) as W0.
  pose proof (cellsW_ub (blk p (Lp p - 2))) as U. rewrite blk_len in U. lia.
Qed.
Theorem fzcl_m4 p : 1 <= p -> exists k, fzcl p = 4 * k /\ 6 * p + 11 <= 4 * k <= 9 * p + 11.
Proof.
  intro Hp. destruct (fzcl_form p Hp) as (w & E & B). pose proof (Ew_m4 w) as M. destruct (Lp_mod4 p Hp) as (a & Ea).
  pose proof (Z.div_mod (lin3e17_any.Ew w) 4 ltac:(lia)) as D. rewrite M in D. exists (Z.to_nat (Z.of_nat p + 3 * Z.of_nat a + 2 - lin3e17_any.Ew w / 4)). lia.
Qed.
Lemma tightE_eq P (g : nat) : 1 <= P -> (32 * p4 (2 * P) + 60 * Z.of_nat P <= Z.of_nat g)%Z ->
  exists k, fzcl (2 * P + 2) = 4 * k /\ 12 * P + 23 <= 4 * k <= 18 * P + 29 /\
  (Z.of_N (tightE (2 * P + 2) (N.of_nat g)) = Z.of_nat g - 32 * p4 (2 * P) - 8 * Z.of_nat P - 20 + 4 * Z.of_nat k)%Z /\
  (bneedG (2 * P + 2) <= N.of_nat g + 8 * LpN (2 * P))%N.
Proof.
  intros HP HG. destruct (fzcl_m4 (2 * P + 2) ltac:(lia)) as (k & Ek & Bk). exists k. split; [exact Ek|]. split; [lia|].
  assert (E1 : (p4 (S (2 * P)) = 3 * Z.of_nat (Lp (2 * P)) + 1)%Z) by apply lin3e136_gap.p4_Lp.
  rewrite lin3e105_skel.p4S' in E1.
  assert (E2 : Lp (2 * P + 1) = 4 * Lp (2 * P) + 1) by (replace (2 * P + 1) with (S (2 * P)) by lia; reflexivity).
  pose proof (LpN_eq (2 * P)) as L0. pose proof (LpN_eq (2 * P + 1)) as L1.
  unfold tightE, bneedG. rewrite lin3e0_fastphi.LpF_eq, Ek.
  replace (2 * P + 2 - 2) with (2 * P) by lia. replace (2 * P + 2 - 1) with (2 * P + 1) by lia.
  rewrite L0, L1, E2. pose proof (lin3d18_late.Lp_ge (2 * P)) as LG. generalize dependent (Lp (2 * P)). generalize dependent (p4 (2 * P)). clear -Bk HP. intros. split; lia.
Qed.
Theorem tight_of_rest P g : 64 <= P -> g mod 4 = 3 ->
  ((33 * p4 (2 * P) <= Z.of_nat g <= 36 * p4 (2 * P) - 20 * Z.of_nat P)%Z \/
   (36 * p4 (2 * P) + 20 * Z.of_nat P <= Z.of_nat g <= 40 * p4 (2 * P) - 20 * Z.of_nat P)%Z) ->
  tightB (2 * P + 2) (N.of_nat g) = true.
Proof.
  intros HP M4 HB.
  pose proof (lin3e123_tg.BQ_UU (2 * P) ltac:(lia)) as V. pose proof (lin3e123_tg.BQ_ge (2 * P)) as V1.
  unfold lin3e123_tg.UU in V. change (2 ^ 32)%Z with 4294967296%Z in V.
  assert (PL : (Z.of_nat (polyL (2 * P)) + 24 * Z.of_nat P <= BQ (2 * P))%Z).
  { Local Transparent BQ. unfold polyL, BQ. cbv zeta. pose proof (mf_Z (2 * P)) as Em. polys (2 * P). lia. }
  Local Opaque BQ.
  destruct (tightE_eq P g ltac:(lia) ltac:(lia)) as (k & Ek & Bk & Ee & Bn).
  assert (E1 : (p4 (S (2 * P)) = 3 * Z.of_nat (Lp (2 * P)) + 1)%Z) by apply lin3e136_gap.p4_Lp.
  rewrite lin3e105_skel.p4S' in E1. pose proof (LpN_eq (2 * P)) as L0.
  assert (P4m : exists c, p4 (2 * P) = (4 * c)%Z).
  { exists (p4 (2 * P - 1)). rewrite <- lin3e105_skel.p4S'. f_equal. lia. }
  destruct P4m as (c & Ec).
  assert (R3 : (tightE (2 * P + 2) (N.of_nat g) mod 4 = 3)%N).
  { apply N2Z.inj. rewrite N2Z.inj_mod, Ee, Ec. pose proof (Nat.div_mod_eq g 4) as D. rewrite M4 in D.
    replace (Z.of_nat g - 32 * (4 * c) - 8 * Z.of_nat P - 20 + 4 * Z.of_nat k)%Z
      with (3 + (Z.of_nat (g / 4) - 32 * c - 2 * Z.of_nat P - 5 + Z.of_nat k) * 4)%Z by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  unfold tightB. cbv zeta. replace (2 * P + 2 - 2) with (2 * P) by lia. rewrite R3.
  replace (4 <=? 2 * P + 2) with true by (symmetry; apply Nat.leb_le; lia).
  replace (N.leb (bneedG (2 * P + 2)) (N.of_nat g + 8 * LpN (2 * P))) with true by (symmetry; apply N.leb_le; exact Bn).
  generalize dependent (tightE (2 * P + 2) (N.of_nat g)). intros e Ee R3. generalize dependent (polyL (2 * P)). intros pol PL.
  replace (N.leb (N.of_nat pol + 12 * N.of_nat (2 * P)) (2 * e)) with true by (symmetry; apply N.leb_le; lia).
  cbn [andb]. rewrite andb_true_r. apply orb_true_iff. destruct HB as [HB|HB].
  - left. apply N.leb_le. lia.
  - right. apply andb_true_iff. split; apply N.leb_le; lia.
Qed.
End lin3w58_band.

Module lin3xs8_ladcell.
(* the K1 wake over fzB p with too little room, small register at any level w = p - 2 - i. *)
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec
 lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_sweep lin3e107_frzv
 lin3e107_cfold lin3e126_frz2 lin3e126_foldz lin3e133_frzb lin3e98_frz0 lin3w58_desc lin3v07_cell lin3w58_cell lin3xs8_lad.
Local Open Scope nat_scope.
Fixpoint hsL (w i : nat) : list N := match i with O => [] | S j => (6 * lin3e0_fastphi.LpF (w + S j))%N :: hsL w j end.
Lemma lbeh_train w P1 e g i r : lbeh w P1 e g i r = lin3d25_train.trainR (map N.to_nat (hsL w i)) (tbeh w P1 e g r).
Proof.
  induction i as [|i IH]; [reflexivity|]. cbn [hsL map lin3d25_train.trainR]. rewrite <- IH. unfold lbeh. cbn [lbody].
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq. replace (N.to_nat (6 * N.of_nat (Lp (w + S i)))) with (6 * Lp (w + S i)) by lia. reflexivity.
Qed.
End lin3xs8_ladcell.

Module lin3xs8_ladfold.
(* the fold of the two words when the short one has too little room, small register at any level w <= p - 2.  With E = g1 + 8 LpN w - need: 2 LpN w <= need - g1 <= 8 LpN w up to O(w). *)
Import lin3r_rules lin3e0_fastphi lin3e17_val lin3e51_wakef lin3e105_skel lin3e82_word lin3e126_foldz lin3e111_conv lin3e758_cash lin3e758_atom
 lin3e758_cost lin3e758_width lin3e758_floor lin3e758_ice lin3e683_rank lin3i03_meter lin3r_round lin3b1_jump lin3e93_frz lin3e107_cfold lin3k_phi
 lin3c1_entry lin3e98_frz0 lin3e136_frz lin3v07_zero lin3w58_frzn lin3w58_life lin3w58_desc lin3w58_cell lin3e93_sweep lin3xs8_lad lin3xs8_ladcell.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e107_sweep.vfrzX lin3e131_foldw.frz1F lin3e111_marg.BQ p4 vmk vtrain vend.
Lemma deep_L w i : exists x, Lp (w + i) = Lp w + x /\ i <= x.
Proof. induction i as [|i (x & E & I)]; [exists 0; rewrite Nat.add_0_r; lia|]. exists (4 * Lp (w + i) + 1 - Lp w). replace (w + S i) with (S (w + i)) by lia. cbn [Lp]. pose proof (lin3e51_blife.Lp_ge (w + i)). lia. Qed.
Definition ladE (p w : nat) (g1 : N) : N := (g1 + 8 * LpN w - bneedG p)%N.
Definition ladX (p w : nat) (g1 : N) : N := (3 * ladE p w g1 + 20)%N.
Definition ladR (p w : nat) (g1 : N) : N := (6 * LpN (p + 1) - 8 * LpN w - 2 * ladE p w g1 - 20)%N.
Definition ladY (p w : nat) (g1 : N) : N := (bnE w + ladR p w g1)%N.
Definition ladO (p : nat) (g1 g2 : N) (r : side) : side := fzB p ([S0]^^(N.to_nat g1) *> fzB (p + 1) ([S0]^^(N.to_nat g2) *> r)).
Definition ladL (p : nat) (g1 g2 : N) : nat := length (fzBL p (N.to_nat g1)) + length (fzBL (p + 1) (N.to_nat g2)).
End lin3xs8_ladfold.
