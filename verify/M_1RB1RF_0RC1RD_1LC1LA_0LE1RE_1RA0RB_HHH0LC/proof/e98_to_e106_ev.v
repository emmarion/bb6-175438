(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e56_to_e71_step e93_to_e191_boundary b2_to_s3_walk c3_to_d16_seeds d27_to_d36_late e17_to_e54_endl e21_to_e196_balance
 e25_to_e67_next e50_to_e87_run e51_to_z07_low e63_to_e72_lev e70_to_e84_gen e136_to_e608_balance e74_to_e76_ev e77_to_e98_inst e98_frz0_to_wake
 e9_to_e16_pi r_to_t_count d20_to_d32_climb.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e98_real.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e69_easy lin3e69_seq lin3e35_kap lin3e56_memo lin3e67_step lin3e74_cyc
 lin3e76_gap lin3e36_res lin3e9_unit lin3e77_real lin3e95_wake lin3e51_vseg lin3e51_wakef lin3r20_round lin3e9_inv lin3e98_frz0 lin3e98_wake
 lin3e65_const.
Lemma fz_cells p : (2 <= Lp p)%nat -> N.of_nat (lin3b1_jump.rl (Tp :: T1 :: fzr p)) = (11 + 6 * N.of_nat p + kapG 2 p)%N.
Proof.
  intro H2. rewrite fzr_eq.
  pose proof (cells_fam (FO p t1) (2 * LpN p - 1)%N (or_intror eq_refl)) as CF. rewrite cellsO in CF.
  cbn [maxSN baseF hdF rrF levF isOdd tlen] in CF. pose proof (LpN_eq p) as EL.
  assert (X1 : ((2 * LpN p - 1 =? 0) = false)%N) by (apply N.eqb_neq; lia).
  assert (X2 : ((2 * LpN p - 1 <=? LpN p) = false)%N) by (apply N.leb_gt; lia).
  rewrite X1, X2 in CF.
  replace (N.to_nat (2 * LpN p - 1)) with (2 * Lp p - 1)%nat in CF by lia.
  unfold kapG, gB in *. replace (LpN p - 2)%N with (2 * LpN p - 1 - LpN p - 1)%N by lia. change (tlen t1) with 1%nat in CF. lia.
Qed.
Theorem Nfz_real ka : (3 <= ka)%nat -> N.of_nat (Nfz (P0K ka)) = bneed (P0K ka).
Proof.
  intro Hk. set (P0 := P0K ka).
  assert (EP : N.of_nat P0 = (23 * LpN (ka - 1) + 4)%N) by (unfold P0, P0K, lK; lia).
  pose proof (proj1 (lin3e35_kap.near_B (ka - 1) 2 P0 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))) as KB.
  pose proof (lin3d16_epk.Lp_ge4 (ka - 1)) as L4. pose proof (LpN_eq (ka - 1)) as EL1.
  assert (H2 : (2 <= Lp P0)%nat).
  { pose proof (LpN_16 P0 ltac:(lia)) as H16. pose proof (LpN_eq P0). lia. }
  pose proof (fz_cells P0 H2) as FC. pose proof (frz_room0 P0) as FR.
  unfold bneed. pose proof (LpN_eq P0) as EL.
  lia.
Qed.
Lemma GK_mod4 m0 l j : (1 <= m0)%nat -> Level m0 l -> exists m, Z.of_N (GK (m0 + 2) j) = 4 * m.
Proof.
  intros Hm HL. pose proof (GK_val m0 l Hm HL j) as E.
  exists (Z.of_N (GK (m0 + 2) j) / 4). lia.
Qed.
(* The cells in front of the frozen word pay every start of the register. *)
Lemma row_long m0 l : (1 <= m0)%nat -> Level m0 l -> (48 * lp l + 152 <= lastRow (m0 + 2))%nat.
Proof.
  intros Hm HL. pose proof (GK_val m0 l Hm HL (listEnd (m0 + 2))) as E. pose proof (P4_big m0 l Hm HL) as PL. pose proof (lev_pa m0 l Hm HL) as Pa. pose proof (lev_am m0 l Hm HL) as Am.
  assert (X1 : 1 <= 16 ^ Z.of_nat (listEnd (m0 + 2))) by (apply (Z.pow_le_mono_r 16 0); lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ (1440 * aL m0 + 828) ltac:(lia) X1) as X2.
  set (X := (1440 * aL m0 + 828) * 16 ^ Z.of_nat (listEnd (m0 + 2))) in *.
  pose proof (Z.mul_le_mono_nonneg_r _ _ X ltac:(lia) PL) as Y1. pose proof (Z.mul_le_mono_nonneg_l _ _ (4 ^ Z.of_nat (lp l)) ltac:(lia) X2) as Y2.
  assert (Y3 : 4 ^ Z.of_nat (lp l) * 828 <= 4 ^ Z.of_nat (lp l) * ((1440 * aL m0 + 828) * 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
  unfold lastRow. lia.
Qed.
(* The leading digit determines how much room Y can use. Both the
   wake and the subsequent meter need only the resulting bounds. *)
Lemma wake_real m0 l hb w G Y (c d : nat) : (1 <= m0)%nat -> Level m0 l ->
  let p := lp l in let P := 4 ^ Z.of_nat p in let h := hdd hb in let j := listEnd (m0 + 2) in
  length w = (2 * p + 5)%nat ->
  Ew w = (1 + Z.of_nat h) * 4 ^ Z.of_nat (2 * p + 6) - 4 - 2 * Y - Z.of_nat c ->
  (G + N.of_nat c = 3 * GK (m0 + 2) j + 18 * N.of_nat p + 56)%N -> c = (4 * d)%nat -> (c <= 48 * p + 152)%nat ->
  (if hb then 145 else 3072) * (P * P) <= Y <= (if hb then 512 else 3200) * (P * P) ->
  12 * Z.of_nat (2 * p + 5) <= Ew w /\
  wake_run h w (N.to_nat G) (P0K (m0 + 2)) (4 * p + 11)
    (16 * absIseg 0 (2 * p + 3) (Iw p Y (GK (m0 + 2) j)) + 16).
Proof.
  intros Hm HL p P h j Len E Gap C4 Cc YR.
  pose proof (lev_pa m0 l Hm HL) as Pa. fold p in Pa.
  pose proof (GK_room m0 l Hm HL j 0 ltac:(unfold j; lia)) as Cap.
  change (16 ^ Z.of_nat 0) with 1 in Cap. fold p P in Cap.
  assert (Div : (G mod 4 = 0)%N).
  { destruct (GK_mod4 m0 l j Hm HL) as [g GK4]. clear - GK4 Gap Pa C4. lia. }
  assert (Eg : Z.of_N G = 3 * Z.of_N (GK (m0 + 2) j) + 18 * Z.of_nat p + 56 - Z.of_nat c) by lia.
  rewrite (P0K_real m0 l Hm HL).
  pose proof (wake_law h w G (2 * p + 3) ltac:(unfold h; destruct hb; cbn; lia)
      ltac:(intros ->; cbn in Len; lia) ltac:(lia) Div) as Run.
  cbv zeta in Run. rewrite Len in Run. unfold wakeV in Run.
  replace (2 * p + 5 + (2 * p + 3) + 3)%nat with (4 * p + 11)%nat in Run by (clear; lia).
  assert (EI : Iwk h (2 * p + 5) (2 * p + 3) (Ew w - Z.of_N G) = Iw p Y (GK (m0 + 2) j)).
  { unfold Iwk, Iw. rewrite E, Eg. replace (S (2 * p + 3)) with (2 * p + 4)%nat by (clear; lia).
    rewrite (double_power p 5), (double_power p 6).
    change (4 ^ Z.of_nat 5) with 1024. change (4 ^ Z.of_nat 6) with 4096. ring. }
  rewrite EI in Run. rewrite absIseg_eq, dtsN_dseg in *.
  pose proof (lin3d32_climb.six_Lp (2 * p + 3)) as L.
  replace (S (2 * p + 3)) with (2 * p + 4)%nat in L by (clear; lia).
  assert (PM : e54_to_e90_res.lin3e90_pair.passes (2 * p + 5) = (6 * p + 22)%nat) by (unfold e54_to_e90_res.lin3e90_pair.passes; lia).
  pose proof (P4_big m0 l Hm HL) as PL. fold p P in PL.
  assert (XP : Z.of_nat p < P) by (apply Z.pow_gt_lin_r; clear; lia).
  assert (XX : Z.of_nat p * Z.of_nat p <= P * P) by (apply Z.mul_le_mono_nonneg; clear - XP; lia).
  assert (PP : 1000000 * P <= P * P) by (apply Z.mul_le_mono_nonneg_r; clear - PL; lia).
  unfold Iw in *. rewrite double_power in E, Run, L. rewrite (double_power p 3) in Run.
  rewrite (double_power p 4) in Run |- *. fold P in E, Run, L |- *.
  split; [|apply Run]; clear - E Eg Cap PL PP XP XX YR L PM Cc; unfold h in *; destruct hb; cbn [hdd Z.of_nat] in *; lia.
Qed.
End lin3e98_real.

Module lin3e106_cons.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e35_kap lin3e9_unit lin3e51_wakef lin3c3_marker
 lin3e98_frz0 lin3e98_wake lin3e98_real lin3e98_case lin3e107_cfold lin3e82_word lin3e93_sweep lin3e136_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation rl := lin3b1_jump.rl.
Local Notation cellsW := lin3s7_blk.cellsW.
Lemma fzB_lf p r : fzB p r = ([S1]^^7 ++ flat (T1 :: fzr p)) *> r.
Proof. unfold fzB. rewrite rs_flat, Str_app_assoc. reflexivity. Qed.
Lemma rl_fz p : Nfz p + rl (T1 :: fzr p) = 8 * Lp p + 4 * p + 11.
Proof. pose proof (frz_room0 p) as H. cbn [rl rtl] in *. lia. Qed.
Local Open Scope Z_scope.
Lemma Nfz_kap p : (1 <= p)%nat -> 8 * Z.of_nat (Lp p) - Z.of_nat (Nfz p) = 2 * Z.of_nat p - 1 + Z.of_N (kapG 2 p).
Proof.
  intro Hp. pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5. pose proof (fz_cells p ltac:(lia)) as FC. pose proof (frz_room0 p) as FR. lia.
Qed.
(* The marker accepts the raw word from the train. Count cells over the
   entire run, so no gap or index is needed at the intermediate word. *)
Lemma after_marker (A : Q * tape) L q0 hb w G0 P0 q V (ns g b h : nat) rr :
  length w = q0 -> (1 <= q)%nat -> (1 <= P0)%nat -> b = Nfz P0 ->
  A -[tm]->+ cfgR L ns (regP [hdd hb] w) ([S0]^^G0 *> fzB P0 ([S0]^^g *> mk6 *> [S0]^^h *> rr)) ->
  wake_run (hdd hb) w G0 P0 q V -> (b <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  let s := (K1, [], S q, 4 * I + 28 - Z.of_nat h) : sst in
  exists U n c, Rep s U (N.of_nat (h - c)) /\ okG U /\ (c <= 32 * q + 28)%nat /\ (exists m, c = 4 * m)%nat /\
    Z.of_nat (n + clS s U) = Z.of_nat ns + Z.of_N (cellsW w) + Z.of_nat (hdd hb) + Z.of_nat G0 + 6 * Z.of_nat q0 + 6 * Z.of_nat P0 + Z.of_N (kapG 2 P0) + 19 - 6 * Z.of_nat q +
      Z.of_nat g + Z.of_nat c + 6 * Z.of_nat (S q) + 9 /\
    A -[tm]->+ cfgS s U L n ([S0]^^(h - c) *> rr).
Proof.
  intros HL Hq HP0 -> RA (Z & j & LZ & EZ & RZ) Hg Hg4 I HI1 HI2 Hh.
  set (G := N.of_nat (g - Nfz P0)).
  assert (HG : (G mod 4 = 1)%N).
  { unfold G. change 4%N with (N.of_nat 4). rewrite <- Nat2N.inj_mod, Hg4. reflexivity. }
  pose proof (win_law Z G h ltac:(intros ->; cbn in LZ; lia) HG) as M.
  cbv zeta in M. rewrite LZ, EZ in M. unfold G in M. rewrite nat_N_Z in M. fold I in M.
  destruct (M HI1 HI2 Hh) as (U & k & c & HU & LU & EU & C & CM & RU).
  rewrite Nat2N.id in RU.
  set (n := (3 * k + (3 * j + ns))%nat).
  assert (R : forall l r, cfgR l ns (regP [hdd hb] w)
    ([S0]^^G0 *> fzB P0 ([S0]^^g *> mk6 *> [S0]^^h *> r)) -[tm]->+
    cfgR l n (regP [] U) (tc t1 *> [S0]^^(h - c) *> r)).
  { intros l r. replace g with (Nfz P0 + (g - Nfz P0))%nat at 1 by lia. rewrite zeros_add.
    eapply progress_evstep_trans; [apply RZ|apply RU]. }
  exists U,n,c. split.
  { split; [intros ->; discriminate|]. split; [exact LU|]. split; [reflexivity|]. unfold Eh. cbn [hv]. lia. }
  split; [exact HU|]. split; [exact C|]. split; [exact CM|]. split.
  - assert (RC : forall l r, cfgR l ns (regP [hdd hb] w)
      (([S0]^^G0 ++ ([S1]^^7 ++ flat (T1 :: fzr P0)) ++ [S0]^^g ++ mk6 ++ [S0]^^h) *> r) -[tm]->*
      cfgR l n (regP [] U) ((tc t1 ++ [S0]^^(h - c)) *> r)).
    { intros l r. specialize (R l r). rewrite fzB_lf in R. rewrite !Str_app_assoc. apply progress_evstep. exact R. }
    apply conserve_R in RC.
    rewrite (rl_regP [hdd hb] w ltac:(destruct hb; reflexivity)), (rl_regP [] U eq_refl), HL, LU in RC.
    rewrite !length_app, !lpow_length, flat_len in RC. cbn [length tc hc mk6] in RC.
    pose proof (rl_fz P0). pose proof (Nfz_kap P0 HP0).
    unfold clS. rewrite cl_P, LU by (discriminate || reflexivity). change (lin3e82_word.hc []) with 0%nat. change (tlen (kT K1)) with 1%nat.
    destruct hb; cbn [hdd] in *; lia.
  - eapply progress_trans; [exact RA|apply R].
Qed.
End lin3e106_cons.

Module lin3e106_ev.
Import lin3e69_seq lin3e74_cyc lin3e70_step lin3e16_child lin3e65_const lin3e56_memo lin3e67_step lin3e36_res lin3e106_kc lin3e76_gap lin3e70_real
 lin3e65_child lin3e35_kap lin3e136_frz lin3e76_res.
#[local] Set Default Proof Using "All".
Section LevelCount.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HL : Level m0 l.
Local Notation p := (lp l).
Local Notation a := (aL m0).
Local Notation F := (FF (2 * lp l + 4)).
(* The cells of the list and of the register at the stop: the input of the last visit, up to a term of the level. *)
Definition KspE : Z := lastA m0 l - 264 * a - 82.
Lemma need_law (I : Z) :
  4 * I + 32 + 2 * Z.of_nat (S (4 * p + 11)) + cwx (S (4 * p + 11))
  = 4 * I + 12 * Z.of_nat p + 68.
Proof.
  pose proof (kap1_Sq (m0 + 2) ltac:(lia)) as K. pose proof (lin3e76_gap.P0K_real m0 l Hm HL) as Pe. rewrite Pe in K.
  replace (2 * (2 * p + 3) + 5)%nat with (4 * p + 11)%nat in K by lia. rewrite cwx_kap, K. lia.
Qed.
(* The time of the level less these cells depends on the stop only through what its register reads. *)
Lemma net_law : 15 * (levelTime m0 l - KspE) =
  22 * (F * F) - (2400 * a + 770) * F + 15 * stopY m0 l - 1200 * a + 60 * Z.of_nat p - 287.
Proof.
  rewrite (stop_growth m0 l Hm HL). unfold stepTime. destruct (price15_div p (stopA (Nat.even m0) l) (landY m0)) as [w E]. rewrite E.
  rewrite (Z.mul_comm 15 w), Z.div_mul by lia. unfold lin3e67_pre.price15, UcR, landY in E. rewrite Z.pow_2_r in E.
  pose proof (lev_pa m0 l Hm HL) as Pa. unfold KspE, landY. lia.
Qed.
Definition ClE : Z := KspE + 3 * Z.of_N (GK (m0 + 2) (listEnd (m0 + 2))) + 28 * Z.of_nat p + 112.
Definition ZcE (g : nat) (I : Z) : Z := ClE + Z.of_nat g + 4 * I.
Definition LamE (g : nat) (I : Z) : Z := levelTime m0 l - eAz (S m0) - ZcE g I - 1.
Lemma KspE_bounds : 0 <= KspE /\ KspE mod 4 = 0.
Proof.
  split.
  { destruct (stop_gap m0 l Hm HL) as [EF _]. destruct (last_turn m0 l Hm HL) as [_ T]. pose proof (last_count m0 l Hm HL). destruct (last_size m0 l Hm HL) as (_ & _ & _ & _ & _ & A5 & AP & _).
    unfold KspE, landY in *. lia. }
  pose proof (visit_price m0 l Hm HL (lastJ m0 l)) as VP. rewrite (Q_P4 m0 l Hm HL) in VP. fold (lastV m0 l) in VP.
  destruct (last_size m0 l Hm HL) as (C & EP & X15 & _). unfold KspE, lastA. destruct C as [C|C]; rewrite C in *; lia.
Qed.
Lemma ClE_pos : 0 <= ClE.
Proof. destruct KspE_bounds. unfold ClE. lia. Qed.
Lemma ClE_cap : ClE + 1000 * (a + 1) <= F.
Proof.
  destruct (last_size m0 l Hm HL) as (_ & _ & _ & _ & _ & A5 & AP & P6). pose proof (lastA_cap m0 l Hm HL) as A. pose proof (lev_pa m0 l Hm HL) as Pa.
  pose proof (GK_room m0 l Hm HL (listEnd (m0 + 2)) 0 ltac:(lia)) as Cap. pose proof (Z.mul_le_mono_nonneg_r _ _ (4 ^ Z.of_nat p) ltac:(lia) P6).
  rewrite lin3e69_step.FF_P4. unfold ClE, KspE. lia.
Qed.
End LevelCount.
End lin3e106_ev.
