(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d25_to_s5_absorb d27_to_d36_late e0_to_e0_fastphi e17_to_e54_endl e21_to_e196_balance
 e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e50_to_e54_e3end e50_to_e87_run e51_to_z07_low e56_to_e71_step e63_to_e72_lev e68_to_e70_alg e70_to_e84_gen
 e72_climb_to_climb e72_to_e76_num e74_to_e76_ev e74_to_e91_irr e77_to_e98_inst e98_frz0_to_wake e9_to_e16_pi r_to_t_count.
From L3 Require lin3e107_cons.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e98_real.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d16_epk lin3s7_blk lin3e15_psi lin3e23_seq lin3e65_const lin3e65_lock
 lin3e69_easy lin3e69_seq lin3e35_kap lin3e55_off lin3e56_memo lin3e63_step lin3e67_step lin3e67_lock lin3e74_cyc lin3e55_chk lin3e69_stop lin3e76_num
 lin3e76_gap lin3e76_odd lin3e36_res lin3e29_chain lin3e71_step lin3e9_unit lin3e50_sweep lin3e77_real lin3e95_odd lin3e95_even
 lin3e95_end lin3e95_wake lin3e51_vseg lin3e51_wakef lin3r20_round lin3e9_inv lin3e17_any lin3e98_frz0 lin3e98_wake.
Lemma fz_cells p : (2 <= Lp p)%nat -> N.of_nat (lin3b1_jump.rl (Tp :: T1 :: fzr p)) = (11 + 6 * N.of_nat p + kapG 2 p)%N.
Proof.
  intro H2. rewrite fzr_eq.
  pose proof (cells_fam (FO p t1) (2 * LpN p - 1)%N (or_intror eq_refl)) as CF. rewrite cellsO in CF.
  cbn [maxSN baseF hdF rrF levF isOdd tlen] in CF. pose proof (LpN_eq p) as EL.
  specialize (CF ltac:(lia)).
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
  unfold bneed. rewrite lin3e0_fastphi.LpF_eq. pose proof (LpN_eq P0) as EL.
  lia.
Qed.
Lemma GK_mod4 m0 l j : (1 <= m0)%nat -> NumL l -> LockedL m0 l -> exists m, Z.of_N (GK (m0 + 2) j) = 4 * m.
Proof.
  intros Hm HN HL. pose proof (GK_val m0 l Hm HN HL j) as E.
  exists (Z.of_N (GK (m0 + 2) j) / 4). lia.
Qed.
(* The leading digit determines how much room Y can use. Both the
   wake and the subsequent meter need only the resulting bounds. *)
Lemma wake_real m0 l hb j w G Y : (1 <= m0)%nat -> NumL l -> LockedL m0 l ->
  let p := lp l in let P := 4 ^ Z.of_nat p in let h := hdd hb in
  (2 * j + m0 + 4 <= p)%nat ->
  length w = (2 * p + 5)%nat ->
  Ev w = (1 + Z.of_nat h) * 4 ^ Z.of_nat (2 * p + 6) - 8 - 2 * Y ->
  (G = 3 * GK (m0 + 2) j + 18 * N.of_nat p + 52)%N ->
  145 * (P * P) <= Y <= (if hb then 512 else 3200) * (P * P) ->
  12 * Z.of_nat (2 * p + 5) <= Ew w /\
  wake_run h w (N.to_nat G) (P0K (m0 + 2)) (4 * p + 11)
    (16 * absIseg 0 (2 * p + 3) (Iw p Y (GK (m0 + 2) j)) + 16).
Proof.
  intros Hm HN HL p P h Hj Len E Gap YR.
  pose proof (lev_pa m0 l Hm HN HL) as Pa. fold p in Pa.
  pose proof (GK_room m0 l Hm HN HL j 0 ltac:(lia)) as Cap.
  change (4 ^ Z.of_nat 0) with 1 in Cap. fold p P in Cap.
  assert (Div : (G mod 4 = 0)%N).
  { destruct (GK_mod4 m0 l j Hm HN HL) as [g GK4]. clear - GK4 Gap Pa. lia. }
  assert (Eg : Z.of_N G = 3 * Z.of_N (GK (m0 + 2) j) + 18 * Z.of_nat p + 52) by lia.
  rewrite Ew_Ev in E. rewrite (P0K_real m0 l Hm HN HL).
  pose proof (wake_law h w G (2 * p + 3) ltac:(unfold h; destruct hb; cbn; lia)
      ltac:(intros ->; cbn in Len; lia) ltac:(lia) Div) as Run.
  cbv zeta in Run. rewrite Len in Run. unfold wakeV in Run.
  replace (2 * p + 5 + (2 * p + 3) + 3)%nat with (4 * p + 11)%nat in Run by (clear; lia).
  assert (EI : Iwk h (2 * p + 5) (2 * p + 3) (Ew w - Z.of_N G) = Iw p Y (GK (m0 + 2) j)).
  { unfold Iwk, Iw. rewrite E, Eg. replace (S (2 * p + 3)) with (2 * p + 4)%nat by (clear; lia).
    rewrite (double_power p 5), (double_power p 6).
    change (4 ^ Z.of_nat 5) with 1024. change (4 ^ Z.of_nat 6) with 4096. ring. }
  rewrite EI in Run. rewrite absIseg_eq, dtsN_dseg in *.
  pose proof (six_Lp (2 * p + 3)) as L.
  replace (S (2 * p + 3)) with (2 * p + 4)%nat in L by (clear; lia).
  assert (PM : mf0 (2 * p + 5) = (16 * (p * p) + 84 * p + 110)%nat).
  { cbv [mf0 e54_to_e90_res.lin3zg_touch.mE]. ring. }
  pose proof (P4_big m0 l Hm HN HL) as PL. fold p P in PL.
  assert (XP : Z.of_nat p < P) by (apply Z.pow_gt_lin_r; clear; lia).
  assert (XX : Z.of_nat p * Z.of_nat p <= P * P) by (apply Z.mul_le_mono_nonneg; clear - XP; lia).
  assert (PP : 1000000 * P <= P * P) by (apply Z.mul_le_mono_nonneg_r; clear - PL; lia).
  unfold Iw in *. rewrite double_power in E, Run, L. rewrite (double_power p 3) in Run.
  rewrite (double_power p 4) in Run |- *. fold P in E, Run, L |- *.
  split; [|apply Run]; clear - E Eg Cap PL PP XP XX YR L PM; unfold h in *; destruct hb; cbn [hdd Z.of_nat] in *; lia.
Qed.
Theorem wake_odd_law m0 l : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l ->
  let p := lp l in let P0 := P0K (m0 + 2) in let nn := (kOf l - i0K (m0 + 2) - 1)%nat in
  let Gs := Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)) in
  let Fbs := lin3e74_ctr.finalFb m0 l in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YsZ p (KfL p) Gs Fbs) (GK (m0 + 2) (kOf l - 1))) + 16 in
  12 * Z.of_nat (2 * p + 5) <= Ew (ZfO m0 l) /\
  wake_run (hdd false) (ZfO m0 l) (N.to_nat (gapEnd (m0 + 2) nn 4)) P0 (4 * p + 11) V.
Proof.
  intros Hm Ho HR. pose proof HR as (_ & HN & HL & _).
  destruct (spec_odd m0 l Hm Ho HR) as (_ & _ & _ & Len & _ & E & _).
  pose proof (proj1 (kOf_par m0 l Hm HN HL) Ho) as K.
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  pose proof (Yodd_range m0 l Hm Ho HN HL _ (Yodd_val m0 l Hm Ho HR)) as YR.
  apply (wake_real m0 l false (kOf l - 1) _ _ _ Hm HN HL);
    [lia|exact Len|exact E|exact (gap_odd m0 l Hm Ho HR)|cbv zeta; clear - YR; lia].
Qed.
Theorem wake_even_law m0 l : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l ->
  let p := lp l in let P0 := P0K (m0 + 2) in let nn := (kOf l - i0K (m0 + 2))%nat in
  let G1 := lin3e76_res.counterG l in let F2 := lin3e76_res.counterF l in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YF (S (S p)) p G1 F2) (GK (m0 + 2) (kOf l))) + 16 in
  12 * Z.of_nat (2 * p + 5) <= Ew (ZfE l) /\
  wake_run (hdd true) (ZfE l) (N.to_nat (gapEnd (m0 + 2) nn 4)) P0 (4 * p + 11) V.
Proof.
  intros Hm He HR. pose proof HR as (_ & HN & HL & _).
  destruct (spec_even m0 l Hm He HR) as (_ & _ & _ & Len & _ & E & _).
  pose proof (proj2 (kOf_par m0 l ltac:(lia) HN HL) He) as K.
  apply (wake_real m0 l true (kOf l) _ _ _ ltac:(lia) HN HL);
    [lia|exact Len| |exact (gap_even m0 l Hm He HR)|exact (Yeven_range m0 l Hm He HN HL _ (Yeven_val m0 l Hm He HR))].
  change (1 + Z.of_nat (hdd true)) with 1. rewrite Z.mul_1_l. exact E.
Qed.
End lin3e98_real.

Module lin3e106_cons.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3s7_blk lin3e15_psi lin3e17_word lin3e35_kap lin3e55_off lin3e56_memo
 lin3e63_step lin3e55_chk lin3e76_num lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res lin3e21_res lin3e71_step lin3e48_abse
 lin3e9_unit lin3e50_sweep lin3e58_eb lin3e77_real lin3e95_even lin3e95_end lin3e95_wake lin3e51_vseg lin3e51_wakef lin3r20_round lin3c3_marker
 lin3e17_any lin3e98_frz0 lin3e98_wake lin3e98_real lin3e98_case lin3e82_word lin3e107_cons.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation rl := lin3b1_jump.rl.
Local Notation cellsW := lin3s7_blk.cellsW.
Lemma rden_O_cfg q hb w n l r : okG w -> length w = q -> (1 <= idx w)%N ->
  rden (FO q tE, stOf q hb (idx w), n) l r = cfgR l (N.to_nat n) (regP [hdd hb] w) (tc tE *> r).
Proof.
  intros Hok HL H1. unfold rden. destruct (reg_phi q hb w Hok HL H1) as [E1 _].
  change (fst (phiFN (FO q tE) (stOf q hb (idx w)))) with (fst (phiFN (FO q t1) (stOf q hb (idx w)))). rewrite E1.
  change (snd (phiFN (FO q tE) (stOf q hb (idx w)))) with tE. reflexivity.
Qed.
Lemma rden_E_cfg q Z n l r : okG Z -> length Z = q ->
  rden (FE q t1, idx Z, n) l r = cfgR l (N.to_nat n) (regP [] Z) (tc t1 *> r).
Proof. intros Hok HL. unfold rden. destruct (regE_phi q Z Hok HL) as [E1 E2]. rewrite E1, E2. reflexivity. Qed.
Lemma fzB_lf p r : fzB p r = ([S1]^^7 ++ flat (T1 :: fzr p)) *> r.
Proof. unfold fzB. rewrite rs_flat, Str_app_assoc. reflexivity. Qed.
Lemma rl_fz p : Nfz p + rl (T1 :: fzr p) = 8 * Lp p + 4 * p + 11.
Proof. pose proof (frz_room0 p) as H. cbn [rl rtl] in *. lia. Qed.
Local Open Scope Z_scope.
Lemma Nfz_kap p : (1 <= p)%nat -> 8 * Z.of_nat (Lp p) - Z.of_nat (Nfz p) = 2 * Z.of_nat p - 1 + Z.of_N (kapG 2 p).
Proof.
  intro Hp. pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5. pose proof (fz_cells p ltac:(lia)) as FC. pose proof (frz_room0 p) as FR. lia.
Qed.
Definition WkGen (ns cw : N) (hd G0 P0 q0 q : nat) : Z :=
  Z.of_N ns + Z.of_N cw + Z.of_nat hd + Z.of_nat G0 + 6 * Z.of_nat q0 + 6 * Z.of_nat P0 + Z.of_N (kapG 2 P0) + 19 - 6 * Z.of_nat q.
(* The marker accepts the raw word from the train. Count cells over the
   entire run, so no gap or index is needed at the intermediate word. *)
Lemma after_marker (A : Q * tape) L q0 hb w ns G0 P0 q V (g b h : nat) rr :
  okG w -> length w = q0 -> (1 <= idx w)%N -> (1 <= q)%nat -> (1 <= P0)%nat -> b = Nfz P0 ->
  A -[tm]->+ rden (FO q0 tE, stOf q0 hb (idx w), ns) L ([S0]^^G0 *> fzB P0 ([S0]^^g *> mk6 *> [S0]^^h *> rr)) ->
  wake_run (hdd hb) w G0 P0 q V -> (b <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  exists U n c, okG U /\ length U = S q /\ Ew U + Z.of_nat c = 4 * I + 28 /\
    (c <= 32 * q + 28)%nat /\ (exists m, c = 4 * m)%nat /\
    Z.of_nat n + Z.of_N (cellsW U) = WkGen ns (cellsW w) (hdd hb) G0 P0 q0 q + Z.of_nat g + Z.of_nat c /\
    A -[tm]->+ cfgR L n (regP [] U) (tc t1 *> [S0]^^(h - c) *> rr).
Proof.
  intros Hok HL H1 Hq HP0 -> RA (Z & j & LZ & EZ & RZ) Hg Hg4 I HI1 HI2 Hh.
  set (G := N.of_nat (g - Nfz P0)).
  assert (HG : (G mod 4 = 1)%N).
  { unfold G. change 4%N with (N.of_nat 4). rewrite <- Nat2N.inj_mod, Hg4. reflexivity. }
  pose proof (win_law Z G h ltac:(intros ->; cbn in LZ; lia) HG) as M.
  cbv zeta in M. rewrite LZ, EZ in M. unfold G in M. rewrite nat_N_Z in M. fold I in M.
  destruct (M HI1 HI2 Hh) as (U & k & c & HU & _ & LU & EU & C & CM & RU).
  rewrite Nat2N.id in RU.
  set (n := (3 * k + (3 * j + N.to_nat ns))%nat).
  assert (R : forall l r, cfgR l (N.to_nat ns) (regP [hdd hb] w)
    ([S0]^^G0 *> fzB P0 ([S0]^^g *> mk6 *> [S0]^^h *> r)) -[tm]->+
    cfgR l n (regP [] U) (tc t1 *> [S0]^^(h - c) *> r)).
  { intros l r. replace g with (Nfz P0 + (g - Nfz P0))%nat at 1 by lia. rewrite zeros_add.
    eapply progress_evstep_trans; [apply RZ|apply RU]. }
  exists U,n,c. split; [exact HU|]. split; [exact LU|]. split; [exact EU|].
  split; [exact C|]. split; [exact CM|]. split.
  - assert (RC : forall l r, cfgR l (N.to_nat ns) (regP [hdd hb] w)
      (([S0]^^G0 ++ ([S1]^^7 ++ flat (T1 :: fzr P0)) ++ [S0]^^g ++ mk6 ++ [S0]^^h) *> r) -[tm]->*
      cfgR l n (regP [] U) ((tc t1 ++ [S0]^^(h - c)) *> r)).
    { intros l r. specialize (R l r). rewrite fzB_lf in R. rewrite !Str_app_assoc. apply progress_evstep. exact R. }
    apply conserve_R in RC.
    rewrite (rl_regP [hdd hb] w ltac:(destruct hb; reflexivity)), (rl_regP [] U eq_refl), HL, LU in RC.
    rewrite !length_app, !lpow_length, flat_len in RC. cbn [length tc hc mk6] in RC.
    pose proof (rl_fz P0). pose proof (Nfz_kap P0 HP0). unfold WkGen. destruct hb; cbn [hdd] in *; lia.
  - rewrite (rden_O_cfg q0 hb w ns L _ Hok HL H1) in RA. eapply progress_trans; [exact RA|apply R].
Qed.
Definition ZcGen (ns cw : N) (hd G0 P0 q0 q g : nat) (I : Z) : Z :=
  WkGen ns cw hd G0 P0 q0 q + Z.of_nat g + 4 * I + 28 + 2 * Z.of_nat (S q) + 4.
Lemma zc_gen (A : Q * tape) L q0 hb w ns G0 P0 q V (g b h : nat) rr :
  okG w -> length w = q0 -> (1 <= idx w)%N -> (1 <= q)%nat -> (1 <= P0)%nat -> b = Nfz P0 ->
  A -[tm]->+ rden (FO q0 tE, stOf q0 hb (idx w), ns) L ([S0]^^G0 *> fzB P0 ([S0]^^g *> mk6 *> [S0]^^h *> rr)) ->
  wake_run (hdd hb) w G0 P0 q V -> (b <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  let need := 4 * I + 28 + 2 * Z.of_nat (S q) + Z.of_N (gB (S q) 0) + Z.of_N (lin3e58_eb.cOvN (S q)) in
  need <= Z.of_nat h ->
  let Zc := ZcGen ns (cellsW w) (hdd hb) G0 P0 q0 q g I in
  0 <= Zc /\
  A -[tm]->+ lin3w_wipe.CHr L [] (repeat Tp (Z.to_nat Zc)) (fzB q ([S1] *> [S0]^^(Z.to_nat (Z.of_nat h - need)) *> rr)).
Proof.
  intros Hok HL H1 Hq HP0 Eb RA W Hg Hg4 I HI1 HI2 Hh need HB Zc.
  destruct (after_marker A L q0 hb w ns G0 P0 q V g b h rr Hok HL H1 Hq HP0 Eb RA W Hg Hg4 HI1 HI2 Hh)
    as (U & n & c & HU & LU & EU & C & _ & Width & R).
  fold I in EU. destruct (okG_blk U HU) as (HF & Hlt & _). rewrite LU in Hlt.
  pose proof (idx3 U HF) as IU. rewrite Ew_Ev, LU in IU.
  assert (EZ : Zc = Z.of_N (3 * idx U + N.of_nat n + 4)).
  { unfold Zc, ZcGen. clear - IU Width EU. lia. }
  split; [rewrite EZ; lia|]. eapply progress_trans; [exact R|].
  pose proof (life_val (S q) U HU LU) as Price.
  pose proof (ovf1 q (idx U) L [] (N.of_nat n) (Z.to_N (Z.of_nat h - need)) rr Hq Hlt) as RO.
  rewrite (proj1 (regE_phi (S q) U HU LU)), Nat2N.id in RO.
  replace (N.to_nat (usedFN (FE (S q) t1) (idx U) (idx U) + cOvN (S q) + Z.to_N (Z.of_nat h - need)))
    with (h - c)%nat in RO by (unfold need in *; clear - Price EU HB; lia).
  rewrite EZ, <- N_nat_Z, Nat2Z.id.
  replace (Z.to_nat (Z.of_nat h - need)) with (N.to_nat (Z.to_N (Z.of_nat h - need))) by lia. exact RO.
Qed.
End lin3e106_cons.

Module lin3e106_ev.
Import lin3k_phi lin3b1_jump lin3e16_child lin3s7_blk lin3e23_seq lin3e65_const lin3e55_off lin3e56_memo lin3e63_step lin3e67_step lin3e55_chk lin3e36_res
 lin3e71_step lin3e58_eb lin3e77_real lin3e95_even lin3e95_end lin3e51_wakef lin3r20_round lin3e98_real lin3e106_cons lin3e106_kc lin3e72_num lin3e72_run
 lin3e76_num lin3e76_gap lin3e70_chk lin3e70_step lin3e70_real lin3e65_child lin3e69_lci lin3e35_cst lin3e35_kap.
#[local] Set Default Proof Using "All".
Section EvenLevel.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation a := (aL m0).
Local Notation z := (zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Local Notation Lm := (LN_ (lp l - 1)).
Local Notation M2 := (S (S (lp l))).
Local Notation EV1 := (EvEF (S (S (lp l))) (lp l - 1) (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation EV2 := (EvEF (S (S (lp l))) (lp l) (G2E (lp l) (lc l) (kOf l) (lgA l) (lgB l))).
Local Notation G1s := (lin3e76_res.counterG l).
Local Notation F2s := (lin3e76_res.counterF l).
Local Notation F := (FF (2 * lp l + 4)).
Definition KspE : Z := EV1 + 16 * z + 104 * Lm + 1944 * a + 600.
Lemma ksp_even : Z.of_N (Z.to_N (cntF M2 p G1s F2s) + 3) + Z.of_N (lin3s7_blk.cellsW (ZfE l)) = KspE.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (spec_even m0 l Hm He HR) as (_ & _ & _ & HLn & _ & _ & EC).
  destruct (h1_ok m0 l Hm He HN HL) as (_ & EF2 & _).
  rewrite FbT_eq in EF2. change (Z.of_N F2s = EV1 - 48 * z - 312 * Lm - 6944 * a - 2124) in EF2.
  destruct (lin3e72_num.tailE m0 l Hm He HN HL) as (_ & _ & Eq & _ & _ & EGt & ESt).
  pose proof (qKz_p m0 l Hm He HN HL) as EK.
  destruct (lin3e76_num.factsR m0 l Hm He HN HL) as (Pa & A21 & La & HL1 & Z0 & Z1 & _ & V1 & _).
  pose proof (lin3e35_cst.cellsW_le (ZfE l)) as CL. rewrite HLn in CL.
  unfold KspE, cntF. cbv zeta.
  unfold lin3e76_res.counterG in *.
  rewrite Eq, EGt, ESt, EK. rewrite EC in *.
  set (cw := lin3s7_blk.cellsW (wJF M2 p _ _)) in *. clearbody cw. lia.
Qed.
Lemma Hm1e : (1 <= m0)%nat. Proof. lia. Qed.
Lemma P0e : P0K (m0 + 2) = (2 * p + 3)%nat.
Proof. pose proof HR as (_ & HN & HL & _). exact (lin3e76_gap.P0K_real m0 l Hm1e HN HL). Qed.
Lemma need_even (I : Z) :
  4 * I + 28 + 2 * Z.of_nat (S (4 * p + 11)) + Z.of_N (gB (S (4 * p + 11)) 0) + Z.of_N (lin3e58_eb.cOvN (S (4 * p + 11)))
  = 4 * I + 12 * Z.of_nat p + 68.
Proof.
  pose proof (gB_Sq0 (m0 + 2) ltac:(lia)) as K1. pose proof (cOvN_Sq (m0 + 2) ltac:(lia)) as K2. rewrite P0e in K1, K2.
  replace (2 * (2 * p + 3) + 5)%nat with (4 * p + 11)%nat in K1, K2 by lia. rewrite K1, K2. lia.
Qed.
Lemma tA_even : 15 * tAzE l =
  22 * F ^ 2 - 120 * (Z.of_nat (2 * p + 4) + 3) * (F + 1) - 127 - 30 * F * (80 * a + 28 - 8 * Z.of_nat p - 30)
  + 5 * (3 * (64 * z + 416 * Lm + 8888 * a + 2714) + 3 * (EV2 - 80 * a - 26) + 2 * F + 60 * Z.of_nat p + 238) + 90.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (lin3e72_num.tailE m0 l Hm He HN HL) as (_ & _ & Eq & _ & _ & EGt & ESt).
  pose proof (qKz_p m0 l Hm He HN HL) as EK. destruct (hb_ok m0 l Hm He HN HL) as (_ & EFb & _).
  pose proof (YzL_all m0 l Hm He HN HL) as EY.
  destruct (N15E_div (lp l) (lc l) (kOf l) (lgA l) (lgB l)) as [w E].
  unfold tAzE. rewrite E. replace (15 * w) with (w * 15) by ring. rewrite Z.div_mul by lia.
  unfold N15E, UcR, cntE in E. cbv zeta in E. rewrite EY, EFb, Eq, EGt, ESt, EK in E.
  replace (15 * (w + 6)) with (15 * w + 90) by ring. rewrite <- E. ring.
Qed.
Lemma net_even : 15 * (tAzE l - KspE) =
  22 * (F * F) - (2400 * a + 770) * F + 15 * YF M2 p G1s F2s - 1200 * a + 60 * Z.of_nat p - 287.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (h1_ok m0 l Hm He HN HL) as (_ & EF2 & _).
  rewrite FbT_eq in EF2. change (Z.of_N F2s = EV1 - 48 * z - 312 * Lm - 6944 * a - 2124) in EF2.
  pose proof tA_even as E. rewrite Z.pow_2_r in E.
  replace (Z.of_nat (2*p+4)) with (2*Z.of_nat p+4) in E by lia.
  unfold KspE, YF. rewrite EF2. unfold lin3e76_res.counterG. lia.
Qed.
Lemma EV_mod4 : EV1 mod 4 = 0 /\ EV2 mod 4 = 0.
Proof.
  pose proof HR as (_ & HN & HL & _).
  pose proof (EV1_15 m0 l Hm He HN HL) as E1. pose proof (EV2_15 m0 l Hm He HN HL) as E2. lia.
Qed.
Lemma tA_mod4 : tAzE l mod 4 = 3.
Proof.
  pose proof HR as (_ & HN & HL & _). destruct (lvE_pa m0 l Hm He HN HL) as [Pa _].
  pose proof tA_even as E. destruct EV_mod4 as [_ E2].
  rewrite (proj1 (lin3e69_step.F_Q m0 l Hm1e HN HL)), Z.pow_2_r in E. lia.
Qed.
Definition ClE : Z := KspE + 3 * Z.of_N (GK (m0 + 2) (kOf l)) + 28 * Z.of_nat p + 112.
Definition ZcE (g : nat) (I : Z) : Z := ClE + Z.of_nat g + 4 * I.
Definition LamE (g : nat) (I : Z) : Z := tAzE l - eAz (S m0) - ZcE g I - 1.
Lemma zcgen_even (g : nat) (I : Z) :
  ZcGen (Z.to_N (cntF M2 p G1s F2s) + 3) (lin3s7_blk.cellsW (ZfE l)) 0 (N.to_nat (gapEnd (m0 + 2) (kOf l - i0K (m0 + 2)) 4))
        (P0K (m0 + 2)) (2 * p + 5) (4 * p + 11) g I = ZcE g I.
Proof.
  pose proof ksp_even as EK. pose proof (gap_even m0 l Hm He HR) as EG.
  unfold ZcGen, WkGen, ZcE, ClE. rewrite (kap2_P0 (m0 + 2) ltac:(lia)), P0e, N_nat_Z, EG. lia.
Qed.
Lemma KspE_bounds : 0 <= KspE /\ KspE mod 4 = 0.
Proof. pose proof ksp_even. destruct EV_mod4 as [E1 _]. unfold KspE in *. lia. Qed.
Lemma ClE_pos : 0 <= ClE.
Proof. destruct KspE_bounds. unfold ClE. lia. Qed.
Lemma ClE_cap : ClE + 1000 * (a + 1) <= F.
Proof.
  pose proof HR as (_ & HN & HL & _).
  destruct (factsE m0 l Hm He HN HL) as (Pa & A & L & _ & _ & Z1 & _ & _ & Q0 & _ & FQ & _).
  destruct (lin3e76_num.atoms m0 l Hm He HN HL) as (_ & EQ & _).
  destruct (lin3e76_num.EV_bds m0 l Hm He HN HL) as (_ & E1 & _).
  pose proof (proj2 (lin3e69_stop.kOf_par m0 l Hm1e HN HL) He) as K.
  pose proof (GK_room m0 l Hm1e HN HL (kOf l) 0 ltac:(clear - K; lia)) as Cap.
  rewrite <- lin3e69_size.pow4_sq in Cap. unfold ClE, KspE. lia.
Qed.
End EvenLevel.
End lin3e106_ev.
