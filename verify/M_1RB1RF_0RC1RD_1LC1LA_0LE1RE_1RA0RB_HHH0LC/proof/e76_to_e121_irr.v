(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d20_to_d39_inst
 d26_to_e65_const d28_to_d44_partial d31_to_e16_pi d40_to_r20_jumpc e109_to_e112_eb e12_to_e17_bval e19_to_e21_chk e22_aend_to_aend e22_to_e55_even
 e25_to_e74_c0 e26_to_e485_digits e29_to_e67_alg e36_to_e78_old e48_to_e88_norm e51_to_e98_case e54_to_e121_law e55_to_e63_step e56_to_e57_ev
 e67_to_e72_word e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e74_to_e78_seq e74_to_e84_seq e78_to_e79_pop m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e121_c0.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r19_jump lin3r20_round lin3s7_blk lin3r13_psi
 lin3e9_unit lin3e15_psi lin3e17_val lin3e17_ddj lin3e22_aend lin3e22_fam lin3e23_seq lin3e48_abse lin3e49_te lin3e50_btrain lin3e51_wakef lin3e58_eb
 lin3e60_c0 lin3e17_any lin3e121_law.
Definition c0cost (p q : nat) (x Fb : N) : Z :=
  let PF := (2 * p + 4 + q + 2)%nat in
  16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 - Z.of_N (baseF (FE PF t1)) + 2 * Z.of_nat PF
  + Z.of_nat (cellsFN (FE PF t1) 0) + Z.of_N (cOvN PF).
Definition c0n0 (p q : nat) (x G Fb : N) : Z :=
  16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 + 2 * Z.of_nat (q + 2) + (aOf p x G - EvEOf p x)
  + Z.of_N (Fb - 4) + Z.of_N (sumN (dtsN q)).
Theorem c0_law p k0 jw x G Fb q (g : N) :
  win0 p k0 jw x = true -> (x < 2 * p4 (S p))%N -> (6 <= G)%N -> (4100 <= Fb)%N ->
  Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)) ->
  ((Fb - 4) mod 4 <= 2)%N ->
  4 ^ Z.of_nat q + 12 * Z.of_nat (2 * p + 4 + q + 2) <= EvEOf p x - Z.of_N (Fb - 4) ->
  c0cost p q x Fb <= Z.of_N g ->
  forall l K rr,
  4 <= c0n0 p q x G Fb /\
  cfgR (ls l K) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
       (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc (p - 1))
          (Dd *> [S0]^^(N.to_nat Fb) *> trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr))) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (Z.to_nat (c0n0 p q x G Fb)))
    (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x Fb)) *> rr)).
Proof.
  intros HW Hx HG HFb ET Hmod HI Hcost l K rr.
  set (rr1 := trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)).
  destruct (aend0_out p k0 jw x G Fb (ls l K) rr1 HW Hx HG HFb ET) as (Hp & u & nE & Hu & Lu & HE & EZ & EQ & R).
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & H1).
  destruct (e22_value p true (wFresh (S p)) u G 2 nE Hp Hw Lw Hu Lu HE EZ EQ) as (V1 & V2 & _ & _).
  rewrite ET in V1. change (Z.of_nat (hdd true)) with 0 in V1, V2. change (Z.of_nat 2) with 2 in V2.
  assert (EE : Ev (wEof true u) = EvEOf p x).
  { unfold EvEOf. apply Z.div_unique_exact; [(clear;lia)|]. rewrite V1. ring. }
  assert (LE : length (wEof true u) = (2 * p + 4)%nat) by (rewrite wE_length, Lu; (clear - HFb HG Hp Lw;lia)).
  set (w := wEof true u) in *.
  assert (Hne : w <> []) by (intro E0; rewrite E0 in LE; cbn in LE; (clear - HFb HG Hp LE Lu; lia)).
  assert (EwE : Ew w = EvEOf p x) by (rewrite <- Ew_Ev; exact EE).
  destruct (dead_lawC [] w (Fb - 4) q eq_refl Hne Hmod ltac:(rewrite LE, EwE; exact HI))
    as (Z & k & ck & A1 & A2 & A3 & A4 & A5 & A6 & RD).
  rewrite LE in A3, A5. rewrite EwE in A4.
  set (PF := (2 * p + 4 + q + 2)%nat) in *.
  set (A := absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q)) in *.
  destruct (okG_blk Z A1) as (HfZ & HltZ & _). rewrite A3 in HltZ.
  assert (HF : famOK (FE PF t1)) by (right; reflexivity).
  pose proof (used_psi (FE PF t1) (idx Z) (idx Z) HF ltac:(cbn [maxSN]; (clear - A2 HFb HG HltZ Hp PF; lia)) (N.le_refl _)) as UP.
  rewrite N.sub_diag in UP.
  pose proof (psiE_G PF Z A1 A3) as PZ. rewrite PZ in UP.
  unfold psi in UP at 1. change (Z.of_N 0) with 0 in UP.
  rewrite Ew_Ev in UP.
  pose proof (idx3 Z HfZ) as I3Z. rewrite A3, Ew_Ev in I3Z.
  pose proof (idx3 w (proj1 (okG_blk w HE))) as I3w. rewrite LE, EE in I3w.
  set (used := usedFN (FE PF t1) (idx Z) (idx Z)) in *.
  assert (Ecost : Z.of_nat ck + Z.of_N used + Z.of_N (cOvN PF) = c0cost p q x Fb).
  { unfold c0cost. cbv zeta. fold PF A. (clear - A A4 HFb HG Hp PF UP used; lia). }
  set (g' := Z.to_N (Z.of_N g - c0cost p q x Fb)).
  assert (Eg : (N.to_nat g - ck)%nat = N.to_nat (used + cOvN PF + g')) by (unfold g'; (clear - Ecost HFb HG Hcost Hp PF used; lia)).
  assert (En0 : c0n0 p q x G Fb = Z.of_N (3 * idx Z + N.of_nat (3 * k + N.to_nat nE) + 4)).
  { unfold c0n0. fold A. unfold aOf. (clear - A A4 A6 EE HFb HG Hp I3Z I3w PF V2 w; lia). }
  split; [rewrite En0; (clear - A A2 A3 A4 A6 EE ET En0 HFb HG Hp I3Z I3w Lw PF V1 w; lia)|].
  rewrite ER. replace (lin3d32_climb.hc (p - 1)) with (map N.to_nat (dtsN p))
    by (replace p with (S (p - 1)) at 1 by (clear - Eg HFb HG Hp Lw PF g' used; lia); apply hc_dts).
  eapply progress_trans; [exact R|].
  rewrite (regET_phi (2 * p + 4) w HE LE).
  pose proof (RD (N.to_nat g) ltac:((clear - Ecost Eg HFb HG Hcost Hp PF g' used; lia)) (ls l K) (N.to_nat nE) rr) as R2.
  unfold rr1. rewrite <- dts_dtsN in R2.
  eapply evstep_progress_trans; [exact R2|].
  pose proof (ovf1 (2 * p + 5 + q) (idx Z) l K (N.of_nat (3 * k + N.to_nat nE)) g' rr ltac:((clear - HFb HG Hp; lia))
                ltac:(replace (S (2 * p + 5 + q)) with PF by (unfold PF; (clear; lia)); exact HltZ)) as R3.
  replace (S (2 * p + 5 + q)) with PF in R3 by (unfold PF; (clear; lia)).
  destruct (regE_phi PF Z A1 A3) as [E1 _]. rewrite E1 in R3.
  rewrite Eg. fold used in R3. rewrite Nat2N.id in R3.
  rewrite En0. replace (Z.to_nat (Z.of_N (3 * idx Z + N.of_nat (3 * k + N.to_nat nE) + 4)))
    with (N.to_nat (3 * idx Z + N.of_nat (3 * k + N.to_nat nE) + 4)) by (clear - A A2 A3 A4 A6 EE ET En0 HFb HG Hp I3Z I3w Lw PF V1 w; lia).
  replace (Z.to_nat (Z.of_N g - c0cost p q x Fb)) with (N.to_nat g') by (unfold g'; (clear; lia)).
  exact R3.
Qed.
Lemma base_cells PF : (1 <= PF)%nat ->
  Z.of_nat (cellsFN (FE PF t1) 0) - Z.of_N (baseF (FE PF t1)) = Z.of_N (gB PF 0).
Proof.
  intro HP.
  assert (H0 : (0 < LpN PF)%N) by (destruct PF as [|P]; [lia|]; rewrite LpN_S; lia).
  set (Z := blkN PF 0).
  assert (A1 : okG Z) by (apply blk_okG; exact H0).
  assert (A3 : length Z = PF) by apply blkN_length.
  assert (I0 : idx Z = 0%N) by (apply idx_blkN; exact H0).
  assert (HF : famOK (FE PF t1)) by (right; reflexivity).
  pose proof (used_psi (FE PF t1) (idx Z) (idx Z) HF ltac:(cbn [maxSN]; lia) (N.le_refl _)) as UP.
  rewrite N.sub_diag in UP.
  pose proof (psiE_G PF Z A1 A3) as PZ. rewrite PZ in UP.
  unfold psi in UP at 1. change (Z.of_N 0) with 0 in UP.
  pose proof (lin3e98_case.life_val PF Z A1 A3) as LV. rewrite <- Ew_Ev in LV. lia.
Qed.
Lemma c0cost_gB p q x Fb : let PF := (2 * p + 4 + q + 2)%nat in
  c0cost p q x Fb = 16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 + 2 * Z.of_nat PF + Z.of_N (gB PF 0) + Z.of_N (cOvN PF).
Proof. intro PF. unfold c0cost. cbv zeta. fold PF. pose proof (base_cells PF ltac:(unfold PF; lia)). lia. Qed.
Lemma c0cost_bnd p q x Fb : let PF := (2 * p + 4 + q + 2)%nat in
  let A := absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) in
  16 * A + 16 + 2 * Z.of_nat PF <= c0cost p q x Fb <= 16 * A + 16 + 5 * Z.of_nat PF + 4.
Proof.
  intros PF A. rewrite c0cost_gB. cbv zeta. fold PF A. pose proof (lin3e98_case.window PF). lia.
Qed.
Lemma c0cost_pos p q x Fb :
  4 ^ Z.of_nat q + 12 * Z.of_nat (2 * p + 4 + q + 2) <= EvEOf p x - Z.of_N (Fb - 4) -> 0 < c0cost p q x Fb.
Proof.
  intro HI. destruct (AnyE_dts2 q (EvEOf p x - Z.of_N (Fb - 4)) 0%N (12 * Z.of_nat (2 * p + 4 + q + 2)) ltac:(cbn; lia) ltac:(lia) HI) as (_ & B & _).
  pose proof (c0cost_bnd p q x Fb) as H. cbv zeta in H. lia.
Qed.
End lin3e121_c0.

Module lin3e76_ev.
Import lin3e22_chk lin3e23_seq lin3e56_memo lin3e74_cyc.
Definition goodb (m0 : nat) (l : Lv) (Fb : N) : bool :=
  ((4100 <=? Fb)%N && (EvEK (lp l) (xqN (m0 + 2) 0) + 6 * Z.of_nat (lp l) + 20 <=? Z.of_N Fb))%bool.
Lemma goodb_ok m0 l Fb : goodb m0 l Fb = true -> Good m0 l 0 Fb.
Proof. unfold goodb, Good. intro H. apply andb_prop in H as [H1 H2]. split; [apply N.leb_le, H1 | apply Z.leb_le, H2]. Qed.
End lin3e76_ev.

Module lin3e85_c0.
Import lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d26_debris lin3d27_death lin3e13_turn lin3e21_chk lin3e65_lock lin3e35_kap lin3e36_deb
 lin3e63_step lin3e74_cyc lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e21_res lin3r_rules lin3r_round lin3t_round
 lin3k_phi lin3e22_stop lin3e23_body lin3e23_seq lin3e25_body lin3e56_memo lin3e78_old lin3e78_word lin3e77_rold lin3e71_step lin3e16_res.
Section C0.
Variable (l:Lv).
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Definition hB0 : Z := WA p - cCA c - 3 * zA p c gA gB 0.
Definition c0N2 (n0 : N) : option N :=
  let m := Z.of_N n0 - 1 in
  let y := m - (hB0 - gB) - cUB c in
  if (1 <=? hB0) && (Z.of_N (lgSB l) <=? m) && (hB0 <=? m) && (gB <=? hB0) && (cKd c <=? y) && (lNA l <=? gdZ p) then Some (Z.to_N (y - cKd c)) else None.
End C0.
Local Open Scope nat_scope.
Lemma oldM_SS ka p g0 R0 j :
  lin3e77_rold.oldM ka p g0 R0 (S (S j)) =
  lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(4 + N.to_nat (GK ka (S j))) *> lin3e77_rold.oldM ka p g0 R0 (S j).
Proof. reflexivity. Qed.
Lemma old_loop1 ka j : (3 <= ka)%nat -> OldOK ka -> (j <= i0K ka - 1)%nat -> forall l0 R,
  cfgR l0 2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2)))
       (memR (P0K ka) 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq 1 j))) R) -[tm]->*
  cfgR (resN l0 (map (chk ka) (seq 1 j))) 2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2))) R.
Proof.
  intros Hk HO Hj l0 R.
  assert (HP : (1 <= P0K ka)%nat) by (unfold P0K; lia).
  pose proof (deb_dsweep (P0K ka) (debB_K ka Hk)) as Hd. rewrite (debc_K ka Hk) in Hd.
  pose proof (e16_loop (P0K ka) 4 HP Hd (map (fun i => (N.to_nat (GK ka i), chk ka i)) (rev (seq 1 j))) l0 R) as X.
  rewrite !map_map in X. cbn [fst snd] in X. rewrite <- map_rev, rev_involutive in X. apply X.
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (i & <- & Hi). apply in_rev, in_seq in Hi.
  cbn [fst snd chk]. destruct (HO i ltac:(lia)) as [Nw HN].
  exact (old_pass ka i Nw Hk ltac:(lia) HN).
Qed.
Lemma chunks_join1 ka nn l0 : (3 <= ka)%nat -> (2 <= i0K ka)%nat ->
  resN (resN l0 (map (fun k => (nk (P0K ka) (dK ka) (G0K ka) k, Wk (P0K ka) (dK ka) (G0K ka) k)) (seq 0 (S nn)))) (map (chk ka) (seq 1 (i0K ka - 1)))
  = resN l0 (map (chk ka) (seq 1 (i0K ka - 1 + S nn))).
Proof.
  intros Hk Hi. rewrite <- resN_app, seq_app, map_app. replace (1 + (i0K ka - 1)) with (i0K ka) by lia.
  rewrite (map_seq_shift (chk ka) (S nn) (i0K ka)).
  do 2 f_equal. apply map_ext. intro k. apply chk_shift. exact Hk.
Qed.
Section Irr.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Variables (jw0 j0 : nat).
Hypothesis HW : winsB (lp l) (m0 + 5) jw0 (m0 + 2) j0 = true.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation P0 := (P0K (m0 + 2)).
Lemma SP0x : S P0 = (2 * p + 4)%nat.
Proof using Hm HR. pose proof HR as (_ & HN & HL & _). rewrite (P0K_real m0 l Hm HN HL). lia. Qed.
Lemma WOv_memx X : lin3m2_ahalf.WOv (2 * p + 4) *> X = D7 (Vpl (S P0)) X.
Proof using Hm HR. rewrite SP0x, lin3e13_turn.WOv_D7. reflexivity. Qed.
Lemma oldM_memR1 X G : forall j,
  [S0]^^(N.to_nat (GK ka (S j))) *> lin3e77_rold.oldM ka p (4 + G) X (S j) =
  memR P0 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq 1 (S j)))) ([S0]^^G *> X).
Proof using Hm HR.
  induction j as [|j IH].
  - cbn [seq rev app map memR lin3e77_rold.oldM]. rewrite WOv_memx. reflexivity.
  - rewrite oldM_SS, WOv_memx, seq_S, rev_app_distr. change (1 + S j) with (S (S j)). cbn [rev app map memR].
    rewrite (zeros_add 4 (N.to_nat (GK ka (S j)))), IH. reflexivity.
Qed.
Theorem death_irr_odd Fb0 R0 G : lin3e25_body.Fin R0 -> Good m0 l 0 Fb0 ->
  Z.to_nat (gapZ p c K ka gA gB Fb0 0) = 4 + G ->
  (lin3d27_death.Kd P0 <= Z.of_nat G - lin3d25_comp.Uout P0)%Z -> Nat.odd m0 = true ->
  exists g', Z.of_nat g' = (Z.of_nat G - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0)%Z /\
  SA p (map N.to_nat (lTkA l)) (Z.to_nat gA) (Z.to_nat gB) 0 Fb0 R0 -[tm]->+
  lin3w_wipe.CHr (resN (LOd m0 l Fb0) (map (chk ka) (seq 1 (k - 1)))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R0).
Proof using Hm HR HW.
  intros HF HG Hg0 Hroom Ho. pose proof (OldOK_all ka ltac:(lia)) as HO. pose proof HR as (_ & HN & HL & _).
  destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _ & IK).
  assert (HP : (1 <= P0)%nat) by (unfold P0K; lia).
  assert (Hi : (2 <= i0K ka)%nat) by (unfold i0K; lia).
  destruct (lin3d31_death.death_casc_E P0 HP (resN (LOd m0 l Fb0) (map (chk ka) (seq 1 (k - 1)))) 2 G R0 Hroom) as (g' & Eg & Hd).
  exists g'. split; [exact Eg|].
  eapply progress_trans; [|exact Hd].
  eapply progress_evstep_trans; [exact (odd_res_real m0 l Hm Ho HR jw0 j0 Fb0 R0 HW HF HG)|].
  rewrite (lin3e77_rold.RoldO_struct m0 l Hm HR jw0 j0 Fb0 R0 HW HG Ho), Hg0.
  replace (i0K ka - 1) with (S (i0K ka - 2)) by lia. rewrite oldM_memR1.
  eapply evstep_trans; [exact (old_loop1 ka (S (i0K ka - 2)) ltac:(lia) HO ltac:(lia) _ _)|].
  replace (S (i0K ka - 2)) with (i0K ka - 1) by lia. rewrite (chunks_join1 ka _ _ ltac:(lia) Hi).
  replace (i0K ka - 1 + S (k - i0K ka - 1)) with (k - 1) by lia. apply evstep_refl.
Qed.
Theorem death_irr_even Fb0 R0 G : lin3e25_body.Fin R0 -> Good m0 l 0 Fb0 ->
  Z.to_nat (gapZ p c K ka gA gB Fb0 0) = 4 + G ->
  (lin3d27_death.Kd P0 <= Z.of_nat G - lin3d25_comp.Uout P0)%Z -> (2 <= m0)%nat -> Nat.even m0 = true ->
  exists g', Z.of_nat g' = (Z.of_nat G - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0)%Z /\
  SA p (map N.to_nat (lTkA l)) (Z.to_nat gA) (Z.to_nat gB) 0 Fb0 R0 -[tm]->+
  lin3w_wipe.CHr (resN (LE l (FbQ p c K ka gA gB 0 Fb0 k)) (map (chk ka) (seq 1 k))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R0).
Proof using Hm HR HW.
  intros HF HG Hg0 Hroom H2 He. pose proof (OldOK_all ka ltac:(lia)) as HO. pose proof HR as (_ & HN & HL & _).
  destruct (fits_even m0 l H2 He HN HL) as (FT & _ & IK & _).
  assert (HP : (1 <= P0)%nat) by (unfold P0K; lia).
  assert (Hi : (2 <= i0K ka)%nat) by (unfold i0K; lia).
  destruct (lin3d31_death.death_casc_E P0 HP (resN (LE l (FbQ p c K ka gA gB 0 Fb0 k)) (map (chk ka) (seq 1 k))) 2 G R0 Hroom) as (g' & Eg & Hd).
  exists g'. split; [exact Eg|].
  eapply progress_trans; [|exact Hd].
  eapply progress_evstep_trans; [exact (even_res_real m0 l H2 He HR jw0 j0 Fb0 R0 HW HF HG)|].
  rewrite (lin3e77_rold.RoldE_struct m0 l Hm HR jw0 j0 Fb0 R0 HW HG H2 He), Hg0.
  replace (i0K ka - 1) with (S (i0K ka - 2)) by lia. rewrite oldM_memR1.
  eapply evstep_trans; [exact (old_loop1 ka (S (i0K ka - 2)) ltac:(lia) HO ltac:(lia) _ _)|].
  replace (S (i0K ka - 2)) with (i0K ka - 1) by lia. rewrite (chunks_join1 ka _ _ ltac:(lia) Hi).
  replace (i0K ka - 1 + S (k - i0K ka)) with k by lia. apply evstep_refl.
Qed.
End Irr.
Local Open Scope Z_scope.
End lin3e85_c0.

Module lin3e91_irr.
Import lin3b1_jump lin3d25_comp lin3d27_death lin3e65_const lin3e69_lci lin3e35_kap lin3e74_cyc lin3e74_ctr lin3e22_chk lin3e22_stop lin3e23_seq
 lin3e23_end lin3e56_memo lin3e71_step lin3e48_abse lin3e17_val.
Lemma absI_aff hs : forall I, absI I hs = 4 ^ Z.of_nat (length hs) * I + absI 0 hs.
Proof.
  induction hs as [|h hs IH]; intro I; [cbn [absI length]; change (4 ^ Z.of_nat 0) with 1; lia|].
  cbn [absI length]. rewrite (IH (4 * I + 4 - Z.of_N h)), (IH (4 * 0 + 4 - Z.of_N h)).
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. ring.
Qed.
Lemma absI_dts q : 15 * absI 0 (dtsN q) = 30 * (4 ^ Z.of_nat q - 1) - 8 * (16 ^ Z.of_nat q - 1).
Proof.
  induction q as [|q IH]; [reflexivity|].
  cbn [dtsN absI]. rewrite absI_aff, dtsN_length, lin3e0_fastphi.LpF_eq.
  pose proof (lin3e17_law.LpN_Z q) as EL. rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia.
  rewrite N2Z.inj_mul. change (Z.of_N 6) with 6.
  assert (E16 : 16 ^ Z.of_nat q = 4 ^ Z.of_nat q * 4 ^ Z.of_nat q).
  { rewrite <- Z.pow_mul_l. reflexivity. }
  set (u := 4 ^ Z.of_nat q) in *. set (w := 16 ^ Z.of_nat q) in *. set (A := absI 0 (dtsN q)) in *. set (LL := Z.of_N (LpN q)) in *.
  clearbody u w A LL. nia.
Qed.
Section Irr.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Hypothesis HNA2 : lNA l <= WB (lp l) - 2.
Hypothesis HSB : Z.of_N (lgSB l) <= 16 ^ Z.of_nat (lp l).
Variables (jw0 j0 : nat).
Hypothesis HW : winsB (lp l) (m0 + 5) jw0 (m0 + 2) j0 = true.
Local Notation p := (lp l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation x0 := (lin3e23_end.x0N (m0 + 2)).
Local Notation HNl := (HNl m0 l HR).
Local Notation HLl := (HLl m0 l HR).
Definition Fb1I (Fb : N) (hs : list N) : Z :=
  16 * absI (EvEK p x0 - Z.of_N (Fb - 4)) hs + Z.of_N Fb + Z.of_N (sumN hs) + 2 * Z.of_nat (length hs)
  - 24 * L + 15 * Z.of_nat p - 530 * a - 43.
Definition gDeath (Fb : N) (hs : list N) : Z :=
  Fb1I Fb hs - EvEK p (xqN kap 0) - 6 * Z.of_nat p - 24 - lin3d25_comp.Uout (P0K kap) - lin3d27_death.Kd (P0K kap).
Lemma absI_big Fb q : (4 <= q)%nat -> Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  80 * Q <= absI (EvEK p x0 - Z.of_N (Fb - 4)) (dtsN q).
Proof using Hm HR.
  clear HSB HNA2 HW. intros Hq HI. rewrite absI_aff, dtsN_length. pose proof (absI_dts q) as E.
  pose proof (Q_big m0 l Hm HNl HLl) as QG. pose proof (P4_big m0 l Hm HNl HLl) as PG.
  assert (E16 : 16 ^ Z.of_nat q = 4 ^ Z.of_nat q * 4 ^ Z.of_nat q) by (rewrite <- Z.pow_mul_l; reflexivity).
  assert (H4 : 256 <= 4 ^ Z.of_nat q) by (change 256 with (4 ^ 4); apply Z.pow_le_mono_r; lia).
  set (u := 4 ^ Z.of_nat q) in *. set (w := 16 ^ Z.of_nat q) in *. set (A := absI 0 (dtsN q)) in *.
  set (I0 := EvEK p x0 - Z.of_N (Fb - 4)) in *. set (qq := Q) in *.
  assert (HI0 : u + qq <= I0) by (unfold I0; lia).
  assert (0 <= qq) by lia.
  clearbody u w A I0 qq. subst w. pose proof (Z.mul_le_mono_nonneg_l _ _ u ltac:(lia) HI0). pose proof (Z.mul_le_mono_nonneg_r _ _ qq ltac:(lia) H4). lia.
Qed.
End Irr.
End lin3e91_irr.

Module lin3e121_irr.
Import lin3e78_old Znumtheory Zpow_facts lin3e17_law lin3r_rules lin3r_round lin3d24_leftend lin3d25_comp lin3d25_train lin3d26_debris lin3d27_death
 lin3e17_val lin3e22_fam lin3e22_chk lin3e23_body lin3e23_seq lin3e25_body lin3e65_const lin3e65_lock lin3e69_lci lin3e69_easy lin3e69_seq lin3e35_kap
 lin3e56_memo lin3e63_step lin3e72_ind lin3e74_ctr lin3e74_run lin3e74_seq lin3e76_gap lin3e76_res lin3e29_chain lin3e16_res lin3e23_end lin3e71_step
 lin3e22_stop lin3e75_all lin3e48_abse lin3e51_wakef lin3e72_join lin3e15_psi lin3b1_jump lin3e60_c0 lin3e50_btrain lin3e85_c0 lin3e91_irr
 lin3e79_room lin3e76_ev lin3e74_c0 lin3e74_cyc lin3e121_c0.
Local Open Scope Z_scope.
Section IrrL.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Hypothesis HNA2 : lNA l <= WB (lp l) - 2.
Hypothesis HSB : Z.of_N (lgSB l) <= 16 ^ Z.of_nat (lp l).
Variables (jw0 j0 : nat).
Hypothesis HW : winsB (lp l) (m0 + 5) jw0 (m0 + 2) j0 = true.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation a := (aL m0).
Local Notation L := (LN_ (lp l)).
Local Notation K := (KfL (lp l)).
Local Notation kap := (m0 + 2)%nat.
Local Notation P4 := (4 ^ Z.of_nat (lp l)).
Local Notation Q := (16 ^ Z.of_nat (lp l)).
Local Notation x0 := (lin3e23_end.x0N (m0 + 2)).
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp l) (KfL (lp l)) (m0 + 2))).
Local Notation HNl := (HNl m0 l HR).
Local Notation HLl := (HLl m0 l HR).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Lemma c0_prem : win0 p (m0 + 5) jw0 x0 = true /\ (x0 < 2 * 4 ^ N.of_nat (S p))%N /\ (6 <= G0)%N /\
  Ev (wFresh (S p)) - Z.of_N (G0 - 2) = Z.of_N (x0 + 2 * 4 ^ N.of_nat (S p)).
Proof using Hm HR HNA2 HW.
  pose proof (lin3e74_c0.a_small m0 l Hm HR HNA2) as [AS A5]. pose proof (lin3e74_c0.x0_val m0 l Hm HR HNA2) as EX.
  pose proof (lin3e74_c0.G0_val m0 l Hm HR HNA2) as EG0.
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG.
  assert (Hp : (1 <= p)%nat) by (destruct HNl as (Hp & _); exact Hp).
  destruct (kOK_ok p K (kOK_KfL p Hp)) as (EE & _ & _).
  assert (E4 : Z.of_N (4 ^ N.of_nat (S p)) = 4 * P4).
  { rewrite N2Z.inj_pow, nat_N_Z, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. }
  split.
  { unfold winsB in HW. apply andb_prop in HW as [HW1 _]. apply andb_prop in HW1 as [HW1 _]. exact HW1. }
  split; [lia|]. split; [lia|].
  rewrite EE. unfold lin3e23_end.G0Z in *. fold x0 in *. lia.
Qed.
Lemma irr_num Fb hs (n0 : N) :
  Z.of_N n0 = 16 * absI (EvEK p x0 - Z.of_N (Fb - 4)) hs + 16 + 2 * Z.of_nat (length hs + 2) + (aOf p x0 G0 - EvEK p x0)
              + Z.of_N (Fb - 4) + Z.of_N (sumN hs) ->
  (4100 <= Fb)%N -> 80 * Q <= absI (EvEK p x0 - Z.of_N (Fb - 4)) hs ->
  c0N2 l n0 = Some (Z.to_N (Fb1I m0 l Fb hs)) /\ goodb m0 l (Z.to_N (Fb1I m0 l Fb hs)) = true /\
  1280 * Q + Z.of_N Fb + Z.of_N (sumN hs) - 24 * L - 530 * a - 43 <= Fb1I m0 l Fb hs.
Proof using Hm HR HNA2 HSB.
  intros En0 HF4 HA.
  destruct (levC m0 l Hm HNl HLl) as (EUA & EUB & ECA & ECB & _ & _ & EKd & EWA & EWB).
  destruct (z_closed m0 l Hm HNl HLl 0) as [A0 _]. change (16 ^ Z.of_nat 0) with 1 in A0.
  pose proof HLl as (_ & EgB & _). pose proof (lin3e74_c0.a_small m0 l Hm HR HNA2) as [AS A5]. pose proof (lev_pa m0 l Hm HNl HLl) as Pa.
  pose proof (lev_L4 m0 l Hm HNl HLl) as L4. destruct (lin3e74_c0.EV0_bd m0 l Hm HR HNA2) as [EB ED].
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  pose proof (lin3e74_c0.EV0_15 m0 l Hm HR HNA2) as E15.
  pose proof (lin3e74_c0.G0_val m0 l Hm HR HNA2) as EG0.
  assert (Hp : (1 <= p)%nat) by (destruct HNl as (Hp & _); exact Hp).
  destruct (kOK_ok p K (kOK_KfL p Hp)) as (_ & EaK & _).
  rewrite EaK, (aK_val m0 l Hm HNl HLl) in En0.
  rewrite Z2N.id in En0 by lia. rewrite EG0 in En0.
  assert (M : 0 <= P4 * (76 + 160 * a)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M2 : 0 <= P4 * (828 + 1440 * a)) by (apply Z.mul_nonneg_nonneg; lia).
  unfold gBk in EgB.
  set (AA := absI (EvEK p x0 - Z.of_N (Fb - 4)) hs) in *.
  assert (EFb : Fb1I m0 l Fb hs = Z.of_N n0 - 1 - (hB0 l - gB) - cUB c - cKd c).
  { unfold Fb1I, hB0. fold AA. rewrite EUB, ECA, EKd, EWA. lia. }
  assert (LB : 1280 * Q + Z.of_N Fb + Z.of_N (sumN hs) - 24 * L - 530 * a - 43 <= Fb1I m0 l Fb hs).
  { unfold Fb1I. fold AA. clear - A5 AA E15 ED HA HF4 Hp Pa;lia. }
  split; [|split; [|exact LB]].
  - unfold c0N2. cbv zeta.
    assert (EhB : hB0 l = 24 * L - 9 * Z.of_nat p + 792 + 1614 * a) by (unfold hB0; rewrite ECA, EWA; lia).
    assert (Egd : gdZ p = 6 * L) by (unfold gdZ; lia).
    assert (C : ((1 <=? hB0 l) && (Z.of_N (lgSB l) <=? Z.of_N n0 - 1) && (hB0 l <=? Z.of_N n0 - 1) && (gB <=? hB0 l)
                 && (cKd c <=? Z.of_N n0 - 1 - (hB0 l - gB) - cUB c) && (lNA l <=? gdZ p))%bool = true).
    { rewrite EhB, Egd, EUB, EKd, EgB. rewrite EWB in HNA2.
      set (qq := Q) in *. set (pp := P4) in *. set (e0 := EvEK p x0) in *. set (na := lNA l) in *. set (sb := Z.of_N (lgSB l)) in *.
      set (nn := Z.of_N n0) in *. set (ss := Z.of_N (sumN hs)) in *. set (ff := Z.of_N (Fb - 4)) in *.
      assert (0 <= ss) by (unfold ss; lia). assert (0 <= ff) by (unfold ff; lia).
      clearbody qq pp e0 na sb nn ss ff AA.
      repeat (apply andb_true_intro; split); apply Z.leb_le; lia. }
    rewrite C, <- EFb. reflexivity.
  - unfold goodb. apply andb_true_intro.
    assert (0 <= Z.of_N (sumN hs)) by lia.
    set (qq := Q) in *. set (pp := P4) in *. set (e0 := EvEK p x0) in *. set (e1 := EvEK p (xqN kap 0)) in *.
    set (ss := Z.of_N (sumN hs)) in *. set (w := P4 * (828 + 1440 * a)) in *. set (u := P4 * (76 + 160 * a)) in *.
    clearbody qq pp e0 e1 ss w u AA.
    split; [apply N.leb_le | apply Z.leb_le; rewrite Z2N.id]; (clear - A5 AS E15 EB ED EFb EKd EUB EgB En0 H HF4 Hp LB M2 PG PL Pa;lia).
Qed.
Lemma irr_step4 Fb (n0 Fb1 : N) R X : c0N2 l n0 = Some Fb1 -> lin3e25_body.Fin X ->
  lin3e23_end.Start p KAc G0 Fb R -[tm]->+ lin3w_wipe.CHr 0inf (KAc ++ KA) (repeat Tp (N.to_nat n0)) X ->
  lin3e23_end.Start p KAc G0 Fb R -[tm]->+ SA p KAc gAn gBn 0 Fb1 X.
Proof using Hm HR.
  intros EN HX W1.
  destruct HR as ((HKA & HKB & MA & _ & MB0) & (Hp & HgA & HgB & HC) & _ & _).
  unfold c0N2 in EN. cbv zeta in EN.
  match type of EN with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
  apply some_inj in EN. subst Fb1.
  apply andb_prop in Eb as [Eb HNA]. apply andb_prop in Eb as [Eb HKd]. apply andb_prop in Eb as [Eb HgBh].
  apply andb_prop in Eb as [Eb Hhm2]. apply andb_prop in Eb as [Hh1 Hhm].
  apply Z.leb_le in HNA, HKd, HgBh, Hh1, Hhm, Hhm2.
  destruct (cstOK_ok p c Hp HC) as (EUA & EUB & ECA & ECB & ETA & ETB & EKd).
  pose proof (mA0_eq p c gA gB Hp HgA HgB HC Hh1) as EM. fold (hB0 l) in EM.
  pose proof (lin3d32_climb.six_Lp p) as E6. fold (gd p) in E6. fold (gdZ p) in E6.
  replace (N.to_nat n0) with (S (N.to_nat n0 - 1))%nat in W1 by lia.
  pose proof (cycle0_gen p _ _ gAn gBn (Z.to_nat (lNA l)) (N.to_nat (lgSB l))
                (N.to_nat n0 - 1)%nat G0 Fb _ X Hp HKA HKB HX MA (MB0 _ (le_n _)) W1 ltac:(lia) ltac:(lia)) as W.
  set (mm := mA p gAn gBn 0) in *.
  rewrite EUB, EKd in W.
  replace (Z.of_nat (N.to_nat n0 - 1 - (S mm - Z.to_nat gB)) - cUB c - cKd c)
    with (Z.of_N n0 - 1 - (hB0 l - gB) - cUB c - cKd c) in W by (clear - EM HgB HgBh Hhm2 mm;lia).
  apply W. lia.
Qed.
Lemma irr_size Fb q : Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  4 ^ Z.of_nat q + 12 * Z.of_nat (2 * p + 4 + q + 2) <= EvEOf p x0 - Z.of_N (Fb - 4).
Proof using Hm HR HNA2.
  clear HSB HW. intro HI. change (EvEOf p x0) with (EvEK p x0).
  pose proof (lin3e74_c0.EV0_15 m0 l Hm HR HNA2) as E15. pose proof (lin3e74_c0.a_small m0 l Hm HR HNA2) as [AS A5].
  pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  assert (EQ : Q = P4 * P4) by exact (Q_P4 m0 l Hm HNl HLl).
  assert (M : 0 <= P4 * (76 + 160 * a)) by (apply Z.mul_nonneg_nonneg; lia).
  pose proof (lin3e112_eb.pow4_lin p) as PLn.
  assert (Hq : (q < 2 * p + 5)%nat).
  { destruct (Nat.lt_ge_cases q (2 * p + 5)) as [H|H]; [exact H|exfalso].
    assert (H2 : 4 ^ Z.of_nat (2 * p + 5) <= 4 ^ Z.of_nat q) by (apply Z.pow_le_mono_r; lia).
    replace (Z.of_nat (2 * p + 5)) with (Z.of_nat p + Z.of_nat p + 5) in H2 by lia.
    rewrite !Z.pow_add_r in H2 by (clear;lia). change (4 ^ 5) with 1024 in H2.
    set (qq := Q) in *. set (pp := P4) in *. set (e0 := EvEK p x0) in *. set (u := pp * (76 + 160 * a)) in *.
    set (w := 4 ^ Z.of_nat q) in *. assert (0 <= Z.of_N (Fb - 4)) by lia. set (ff := Z.of_N (Fb - 4)) in *.
    clearbody qq e0 u w ff. subst qq. clear - E15 H0 H2 HI M PG pp;lia. }
  set (qq := Q) in *. set (pp := P4) in *. clearbody qq pp. lia.
Qed.
Theorem irrL_run Fb q (g : N) rr :
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr ->
  lin3e23_end.Start p KAc G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  SA p KAc gAn gBn 0 (Z.to_N (Fb1I m0 l Fb (dtsN q)))
     (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr))
  /\ Good m0 l 0 (Z.to_N (Fb1I m0 l Fb (dtsN q))).
Proof using Hm HR HNA2 HSB HW.
  intros HF4 Hmod Hq HI Hcost HF.
  destruct c0_prem as (W0 & Hx & HG6 & ET).
  pose proof (absI_big m0 l Hm HR Fb q Hq HI) as HA.
  destruct (c0_law p (m0 + 5) jw0 x0 G0 Fb q g W0 Hx HG6 HF4 ET Hmod (irr_size Fb q HI) Hcost 0inf (KAc ++ KA) rr) as [Hn4 W1].
  set (n0 := Z.to_N (c0n0 p q x0 G0 Fb)).
  assert (En0 : Z.of_N n0 = 16 * absI (EvEK p x0 - Z.of_N (Fb - 4)) (dtsN q) + 16 + 2 * Z.of_nat (length (dtsN q) + 2)
                + (aOf p x0 G0 - EvEK p x0) + Z.of_N (Fb - 4) + Z.of_N (sumN (dtsN q))).
  { unfold n0. rewrite Z2N.id by lia. unfold c0n0. rewrite dtsN_length. reflexivity. }
  destruct (irr_num Fb (dtsN q) n0 En0 HF4 HA) as (EN & EG & _).
  split; [|exact (goodb_ok _ _ _ EG)].
  set (X := fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)) in *.
  assert (HX : lin3e25_body.Fin X) by (apply Fin_fzB, (lin3e25_body.Fin_app [S1]), lin3e25_body.Fin_pow, HF).
  apply (irr_step4 Fb n0 _ _ X EN HX).
  replace (N.to_nat n0) with (Z.to_nat (c0n0 p q x0 G0 Fb)) by (unfold n0; lia). exact W1.
Qed.
Lemma irrL_room Fb hs : 80 * Q <= absI (EvEK p x0 - Z.of_N (Fb - 4)) hs ->
  exists G : nat, Z.to_nat (gapZ p c K kap gA gB (Z.to_N (Fb1I m0 l Fb hs)) 0) = (4 + G)%nat /\
    lin3d27_death.Kd (P0K kap) <= Z.of_nat G - lin3d25_comp.Uout (P0K kap) /\
    Z.of_nat G - lin3d25_comp.Uout (P0K kap) - lin3d27_death.Kd (P0K kap) = gDeath m0 l Fb hs /\ 0 <= gDeath m0 l Fb hs.
Proof using Hm HR HNA2 HSB.
  intros HA.
  pose proof (lin3e74_c0.a_small m0 l Hm HR HNA2) as [AS A5]. pose proof (lev_pa m0 l Hm HNl HLl) as Pa.
  pose proof (lev_L4 m0 l Hm HNl HLl) as L4. destruct (lin3e74_c0.EV0_bd m0 l Hm HR HNA2) as [EB ED].
  pose proof (P4_L m0 l Hm HNl HLl) as PL. pose proof (P4_big m0 l Hm HNl HLl) as PG. pose proof (Q_big m0 l Hm HNl HLl) as QG.
  pose proof (lin3e74_c0.EV0_15 m0 l Hm HR HNA2) as E15.
  assert (LB : 1280 * Q + Z.of_N Fb + Z.of_N (sumN hs) - 24 * L - 530 * a - 43 <= Fb1I m0 l Fb hs).
  { unfold Fb1I. set (AA := absI (EvEK p x0 - Z.of_N (Fb - 4)) hs) in *. lia. }
  pose proof (KdU_bnd (P0K kap) ltac:(unfold P0K; lia)) as KU.
  pose proof (lin3e17_law.LpN_Z (P0K kap)) as ELP.
  replace (Z.of_nat (S (P0K kap))) with (4 + (Z.of_nat p + Z.of_nat p)) in ELP by (rewrite (P0K_real m0 l Hm HNl HLl); lia).
  rewrite Z.pow_add_r, Z.pow_add_r in ELP by (clear - A5 PG Pa;lia). change (4 ^ 4) with 256 in ELP.
  assert (EQ : Q = P4 * P4) by exact (Q_P4 m0 l Hm HNl HLl).
  assert (M : 0 <= P4 * (76 + 160 * a)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M2 : 0 <= P4 * (828 + 1440 * a)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (EG : gapZ p c K kap gA gB (Z.to_N (Fb1I m0 l Fb hs)) 0 = Fb1I m0 l Fb hs - EvEK p (xqN kap 0) - 6 * Z.of_nat p - 20).
  { change (gapZ p c K kap gA gB (Z.to_N (Fb1I m0 l Fb hs)) 0) with (gK p K (xqN kap 0) (Z.to_N (Fb1I m0 l Fb hs))).
    rewrite (gK_val m0 l Hm HNl HLl), Z2N.id; [reflexivity|].
    assert (0 <= Z.of_N (sumN hs)) by lia. assert (0 <= Z.of_N Fb) by lia.
    set (qq := Q) in *. set (pp := P4) in *. clearbody qq pp. lia. }
  unfold gDeath. rewrite EG.
  assert (0 <= Z.of_N (sumN hs)) by lia. assert (0 <= Z.of_N Fb) by lia.
  set (F1 := Fb1I m0 l Fb hs) in *. set (e1 := EvEK p (xqN kap 0)) in *. set (e0 := EvEK p x0) in *.
  set (kd := lin3d27_death.Kd (P0K kap)) in *. set (uo := lin3d25_comp.Uout (P0K kap)) in *. set (lp0 := Z.of_N (LpN (P0K kap))) in *.
  set (qq := Q) in *. set (pp := P4) in *. set (w := P4 * (828 + 1440 * a)) in *. set (u := P4 * (76 + 160 * a)) in *.
  set (ss := Z.of_N (sumN hs)) in *. set (ff := Z.of_N Fb) in *.
  clearbody F1 e1 e0 kd uo lp0 qq w u ss ff.
  assert (HH : pp * pp = qq) by (subst qq; reflexivity). clearbody pp.
  exists (Z.to_nat (F1 - e1 - 6 * Z.of_nat p - 20) - 4)%nat. repeat split; lia.
Qed.
Theorem irrL_death_odd Fb q (g : N) rr :
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr -> Nat.odd m0 = true ->
  exists gd : nat, Z.of_nat gd = gDeath m0 l Fb (dtsN q) /\
  lin3e23_end.Start p KAc G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr (resN (LOd m0 l (Z.to_N (Fb1I m0 l Fb (dtsN q)))) (map (lin3e78_old.chk kap) (seq 1 (lin3e63_step.kOf l - 1))))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K kap) 2)) (repeat Tp 7)
    (lin3d31_death.DdE *> [S0]^^gd *> fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)).
Proof using Hm HR HNA2 HSB HW.
  intros HF4 Hmod Hq HI Hcost HF Ho. destruct (irrL_run Fb q g rr HF4 Hmod Hq HI Hcost HF) as [R1 HG].
  destruct (irrL_room Fb (dtsN q) (absI_big m0 l Hm HR Fb q Hq HI)) as (G & EG & Hroom & Eg & _).
  assert (HFz : lin3e25_body.Fin (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)))
    by (apply Fin_fzB, (lin3e25_body.Fin_app [S1]), lin3e25_body.Fin_pow, HF).
  destruct (death_irr_odd m0 l Hm HR jw0 j0 HW _ _ G HFz HG EG Hroom Ho) as (gd & Egd & R2).
  exists gd. split; [lia|]. exact (progress_trans _ _ _ _ R1 R2).
Qed.
Theorem irrL_death_even Fb q (g : N) rr :
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + Q <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr -> (2 <= m0)%nat -> Nat.even m0 = true ->
  exists gd : nat, Z.of_nat gd = gDeath m0 l Fb (dtsN q) /\
  lin3e23_end.Start p KAc G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr (resN (LE l (FbQ p c K kap gA gB 0 (Z.to_N (Fb1I m0 l Fb (dtsN q))) (lin3e63_step.kOf l))) (map (lin3e78_old.chk kap) (seq 1 (lin3e63_step.kOf l))))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K kap) 2)) (repeat Tp 7)
    (lin3d31_death.DdE *> [S0]^^gd *> fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)).
Proof using Hm HR HNA2 HSB HW.
  intros HF4 Hmod Hq HI Hcost HF H2 He. destruct (irrL_run Fb q g rr HF4 Hmod Hq HI Hcost HF) as [R1 HG].
  destruct (irrL_room Fb (dtsN q) (absI_big m0 l Hm HR Fb q Hq HI)) as (G & EG & Hroom & Eg & _).
  assert (HFz : lin3e25_body.Fin (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)))
    by (apply Fin_fzB, (lin3e25_body.Fin_app [S1]), lin3e25_body.Fin_pow, HF).
  destruct (death_irr_even m0 l Hm HR jw0 j0 HW _ _ G HFz HG EG Hroom H2 He) as (gd & Egd & R2).
  exists gd. split; [lia|]. exact (progress_trans _ _ _ _ R1 R2).
Qed.
End IrrL.
Section SeqL.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation kap := (S n + 2)%nat.
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (KfL (lp (seqL n))) (S n + 2))).
Local Notation x0 := (lin3e23_end.x0N (S n + 2)).
Theorem irrL_seq_odd Fb q (g : N) rr : Nat.even n = true ->
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + 16 ^ Z.of_nat p <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr ->
  exists gd : nat, Z.of_nat gd = gDeath (S n) l Fb (dtsN q) /\
  lin3e23_end.Start p (map N.to_nat (lTkA l)) G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr (resN (LOd (S n) l (Z.to_N (Fb1I (S n) l Fb (dtsN q)))) (map (lin3e78_old.chk kap) (seq 1 (lin3e63_step.kOf l - 1))))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K kap) 2)) (repeat Tp 7)
    (lin3d31_death.DdE *> [S0]^^gd *> fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)).
Proof.
  intros He HF4 Hmod Hq HI Hcost HF.
  assert (Ho : Nat.odd (S n) = true) by (rewrite Nat.odd_succ; exact He).
  exact (irrL_death_odd (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) (gsb_seq n) (jwN n) _ (winsN_eq n _ (wins_all n))
           Fb q g rr HF4 Hmod Hq HI Hcost HF Ho).
Qed.
Theorem irrL_seq_even Fb q (g : N) rr : Nat.odd n = true ->
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + 16 ^ Z.of_nat p <= EvEK p x0 ->
  c0cost p q x0 Fb <= Z.of_N g -> lin3e25_body.Fin rr ->
  exists gd : nat, Z.of_nat gd = gDeath (S n) l Fb (dtsN q) /\
  lin3e23_end.Start p (map N.to_nat (lTkA l)) G0 Fb (trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)) -[tm]->+
  lin3w_wipe.CHr (resN (LE l (FbQ p (lc l) (KfL p) kap (lgA l) (lgB l) 0 (Z.to_N (Fb1I (S n) l Fb (dtsN q))) (lin3e63_step.kOf l))) (map (lin3e78_old.chk kap) (seq 1 (lin3e63_step.kOf l))))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K kap) 2)) (repeat Tp 7)
    (lin3d31_death.DdE *> [S0]^^gd *> fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x0 Fb)) *> rr)).
Proof.
  intros Ho HF4 Hmod Hq HI Hcost HF.
  assert (He : Nat.even (S n) = true) by (rewrite Nat.even_succ; exact Ho).
  assert (H2 : (2 <= S n)%nat) by (destruct n; [discriminate | lia]).
  exact (irrL_death_even (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) (gsb_seq n) (jwN n) _ (winsN_eq n _ (wins_all n))
           Fb q g rr HF4 Hmod Hq HI Hcost HF H2 He).
Qed.
End SeqL.
End lin3e121_irr.
