From BusyCoq Require BB62 Helper TM.
From L3 Require lin3m2_ahalf lin3w_episodes lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3s7_blk lin3e15_psi lin3e17_word lin3e35_kap lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e55_chk lin3e76_num lin3e76_stop lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res lin3e21_res lin3e71_step lin3e48_abse lin3e9_unit lin3e50_sweep lin3e58_eb lin3e77_real lin3e95_even lin3e95_end lin3e95_wake lin3e51_vseg lin3e51_wakef lin3r20_round lin3c3_marker lin3e17_any lin3e98_frz0 lin3e98_real lin3e98_case lin3e82_word lin3e106_width.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Lemma fzB_lf p r : fzB p r = ([S1]^^7 ++ rsL (T1 :: fzr p)) *> r.
Proof. unfold fzB. rewrite rs_rsL, Str_app_assoc. reflexivity. Qed.
Lemma rl_fz p : Nfz p + rl (T1 :: fzr p) = 8 * Lp p + 4 * p + 11.
Proof. pose proof (frz_room0 p) as H. cbn [rl rtl] in *. lia. Qed.
Theorem wake_width q hb w n G p g2 q' Z n' gl : okG w -> length w = q -> (1 <= idx w)%N -> okG Z -> length Z = q' ->
  (forall l rr, rden (FO q tE, stOf q hb (idx w), n) l ([S0]^^G *> fzB p ([S0]^^g2 *> rr)) -[tm]->+
                rden (FE q' t1, idx Z, n') l ([S0]^^gl *> rr)) ->
  N.to_nat n + 6 * q + N.to_nat (cellsW w) + hdd hb + G + 8 * Lp p + 4 * p + 29 + g2 =
  N.to_nat n' + 6 * q' + N.to_nat (cellsW Z) + 9 + gl + Nfz p.
Proof.
  intros Hok HL H1 HokZ HLZ R.
  assert (R' : forall l r, cfgR l (N.to_nat n) (regP [hdd hb] w) ((tc tE ++ [S0]^^G ++ ([S1]^^7 ++ rsL (T1 :: fzr p)) ++ [S0]^^g2) *> r) -[tm]->*
                           cfgR l (N.to_nat n') (regP [] Z) ((tc t1 ++ [S0]^^gl) *> r)).
  { intros l r. specialize (R l r). rewrite (rden_O_cfg q hb w n l _ Hok HL H1), (rden_E_cfg q' Z n' l _ HokZ HLZ), fzB_lf in R.
    rewrite !Str_app_assoc. apply progress_evstep. exact R. }
  apply width_cfgR in R'.
  rewrite (rl_regP [hdd hb] w ltac:(destruct hb; reflexivity)), (rl_regP [] Z eq_refl) in R'.
  rewrite !length_app, !lpow_length, rsL_len in R'. pose proof (rl_fz p) as HF.
  rewrite HL, HLZ in R'. cbn [length tc hc] in R'. destruct hb; cbn [hdd] in *; lia.
Qed.
Theorem eb_width q Z n G h Zc gl : okG Z -> length Z = q ->
  (forall l K r, rden (FE q t1, idx Z, n) (ls l K) ([S0]^^G *> mk6 *> [S0]^^h *> r) -[tm]->+
                 lin3w_wipe.CHr l K (repeat Tp Zc) (fzB q ([S1] *> [S0]^^gl *> r))) ->
  N.to_nat n + 6 * q + N.to_nat (cellsW Z) + G + h + 17 + Nfz q = Zc + gl + 8 * Lp q + 4 * q + 19.
Proof.
  intros Hok HL R.
  assert (R' : forall l r, cfgR (ls l []) (N.to_nat n) (regP [] Z) ((tc t1 ++ [S0]^^G ++ mk6 ++ [S0]^^h) *> r) -[tm]->*
                           lin3w_wipe.CHr l [] (repeat Tp Zc) ((([S1]^^7 ++ rsL (T1 :: fzr q)) ++ [S1] ++ [S0]^^gl) *> r)).
  { intros l r. specialize (R l [] r). rewrite (rden_E_cfg q Z n _ _ Hok HL), fzB_lf in R.
    rewrite !Str_app_assoc. apply progress_evstep. exact R. }
  apply width_cfgR_CHr in R'.
  rewrite (rl_regP [] Z eq_refl), rl_rep in R'.
  rewrite !length_app, !lpow_length, rsL_len in R'. pose proof (rl_fz q) as HF.
  rewrite HL in R'. cbn [length tc hc mk6] in R'. lia.
Qed.
Local Open Scope Z_scope.
Definition ZcGen (ns : N) (cw : N) (hd G0 P0 q0 q g : nat) (need : Z) : Z :=
  Z.of_N ns + Z.of_N cw + Z.of_nat hd + Z.of_nat G0 + Z.of_nat g + need
  + Z.of_N (kapG 2 P0) - Z.of_N (kapG 2 q) + 6 * Z.of_nat q0 + 6 * Z.of_nat P0 - 6 * Z.of_nat q + 18.
Lemma Nfz_kap p : (1 <= p)%nat -> 8 * Z.of_nat (Lp p) - Z.of_nat (Nfz p) = 2 * Z.of_nat p - 1 + Z.of_N (kapG 2 p).
Proof.
  intro Hp. pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5. pose proof (fz_cells p ltac:(lia)) as FC. pose proof (frz_room0 p) as FR. lia.
Qed.
Lemma zc_gen (A : Q * tape) L q0 hb w ns G0 P0 q V (g b h : nat) rr :
  okG w -> length w = q0 -> (1 <= idx w)%N -> (1 <= q)%nat -> (1 <= P0)%nat -> b = Nfz P0 ->
  A -[tm]->+ rden (FO q0 tE, stOf q0 hb (idx w), ns) L ([S0]^^G0 *> fzB P0 ([S0]^^g *> mk6 *> [S0]^^h *> rr)) ->
  (exists Z n' ck, okG Z /\ length Z = q /\ Ew Z + Z.of_N ck = V /\ (ck <= 12 * N.of_nat q)%N /\ (ck mod 4 = 0)%N /\
     forall l r, rden (FO q0 tE, stOf q0 hb (idx w), ns) l ([S0]^^G0 *> fzB P0 ([S0]^^g *> r)) -[tm]->+
                 rden (FE q t1, idx Z, n') l ([S0]^^(g - b - N.to_nat ck) *> r)) ->
  (b + 12 * q <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  let need := 4 * I + 28 + 2 * Z.of_nat (S q) + Z.of_N (gB (S q) 0) + Z.of_N (lin3e58_eb.cOvN (S q)) in
  need <= Z.of_nat h ->
  let Zc := ZcGen ns (cellsW w) (hdd hb) G0 P0 q0 q g need in
  0 <= Zc /\
  A -[tm]->+ lin3w_wipe.CHr L [] (repeat Tp (Z.to_nat Zc)) (fzB q ([S1] *> [S0]^^(Z.to_nat (Z.of_nat h - need)) *> rr)).
Proof.
  intros Hok HL H1 Hq HP0 Eb RA (Z & n' & ck & HokZ & HLZ & HV & Hck & Hm & R) Hg Hg4 I HI1 HI2 Hh need HB Zc.
  pose proof (wake_width q0 hb w ns G0 P0 g q Z n' (g - b - N.to_nat ck) Hok HL H1 HokZ HLZ R) as EQ1.
  set (G := N.of_nat (g - b - N.to_nat ck)).
  assert (HG : (G mod 4 = 1)%N).
  { pose proof (N.div_mod ck 4 ltac:(lia)) as ED. rewrite Hm in ED.
    assert (E : ((g - b) mod 4 = (g - b - N.to_nat ck) mod 4)%nat).
    { replace (g - b)%nat with ((g - b - N.to_nat ck) + N.to_nat (ck / 4) * 4)%nat at 1 by lia. apply Nat.Div0.mod_add. }
    unfold G. change 4%N with (N.of_nat 4). rewrite <- Nat2N.inj_mod, <- E, Hg4. reflexivity. }
  assert (EI : Ew Z - Z.of_N G = I) by (unfold I, G; lia).
  pose proof (eb_rden q Z n' G (N.of_nat h) HokZ HLZ Hq HG) as EB. cbv zeta in EB. rewrite EI in EB.
  destruct (EB HI1 HI2 ltac:(lia) ltac:(fold need; lia)) as (Zc0 & R2). fold need in R2.
  pose proof (eb_width q Z n' (N.to_nat G) (N.to_nat (N.of_nat h)) Zc0 (Z.to_nat (Z.of_N (N.of_nat h) - need)) HokZ HLZ R2) as EQ2.
  assert (EZ : Z.of_nat Zc0 = Zc).
  { unfold Zc, ZcGen. subst b. unfold G in EQ2. rewrite !Nat2N.id in EQ2. rewrite nat_N_Z in EQ2.
    pose proof (Nfz_kap P0 HP0) as K1. pose proof (Nfz_kap q Hq) as K2.
    clear - EQ1 EQ2 Hg Hck HB K1 K2. lia. }
  split; [lia|]. rewrite <- EZ, Nat2Z.id.
  eapply progress_trans; [exact RA|]. eapply progress_trans; [apply R|].
  specialize (R2 L [] rr). unfold G in R2. rewrite !Nat2N.id, nat_N_Z in R2. exact R2.
Qed.
Theorem zc_even m0 l Fb Ktop W0 r0 g h rr : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb ->
  let p := lp l in let P0 := P0K (m0 + 2) in let nn := (kOf l - i0K (m0 + 2))%nat in
  let rhoa := rk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in let na := nk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Wa := Wk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let G1 := G1F p (ost2 (oE l Fb)) in let F2 := Fb2F p (ost3 (oE l Fb)) in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YF (S (S p)) p G1 F2) (GK (m0 + 2) (kOf l))) + 16 in
  let q := (4 * p + 11)%nat in let b := N.to_nat (bneed P0) in
  let A := lin3w_wipe.CHr (resN (LE l Fb) [(na, Wa)]) Ktop W0 r0 in
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> mk6 *> [S0]^^h *> rr ->
  (b + 12 * q <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  let need := 4 * I + 28 + 2 * Z.of_nat (S q) + Z.of_N (gB (S q) 0) + Z.of_N (lin3e58_eb.cOvN (S q)) in
  need <= Z.of_nat h ->
  let Zc := ZcGen (Z.to_N (cntF (S (S p)) p G1 F2) + 3) (cellsW (ZfE l Fb)) 0 (N.to_nat (gapEnd (m0 + 2) nn 4)) P0 (2 * p + 5) q g need in
  0 <= Zc /\
  A -[tm]->+ lin3w_wipe.CHr (LbotE l Fb) [] (repeat Tp (Z.to_nat Zc)) (fzB q ([S1] *> [S0]^^(Z.to_nat (Z.of_nat h - need)) *> rr)).
Proof.
  intros Hm He HR HF p P0 nn rhoa na Wa G1 F2 V q b A HK HW Hrs Hg Hg4 I H1 H2 Hh need HB Zc.
  pose proof (end_even_law m0 l Fb Ktop W0 r0 g (mk6 *> [S0]^^h *> rr) Hm He HR HF) as EL. cbv zeta in EL. specialize (EL HK HW Hrs).
  replace (S (S (lp l)) + lp l + 3)%nat with (2 * lp l + 5)%nat in EL by lia.
  destruct (spec_even m0 l Hm He HR Fb HF) as (_ & Hok & Hi & HLn & _).
  replace (S (S (lp l)) + lp l + 3)%nat with (2 * lp l + 5)%nat in HLn by lia.
  pose proof (Nfz_real (m0 + 2) ltac:(lia)) as ENf. fold P0 in ENf.
  pose proof (wake_even_law m0 l Fb (Z.to_N (cntF (S (S (lp l))) (lp l) G1 F2) + 3)%N (N.of_nat g) Hm He HR HF) as WL. cbv zeta in WL.
  destruct (WL ltac:(fold P0 p; unfold b, q in Hg; lia)) as (Z & n' & ck & B1 & B2 & B3 & B4 & B5 & B6 & B7 & R).
  apply (zc_gen A (LbotE l Fb) (2 * p + 5) true (ZfE l Fb) _ _ P0 q V g b h rr Hok HLn Hi ltac:(unfold q; lia) ltac:(unfold P0, P0K; lia) ltac:(unfold b; lia) EL); try assumption.
  exists Z, n', ck. split; [exact B1|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|]. split; [exact B6|].
  intros l0 r. specialize (R l0 r). rewrite Nat2N.id in R.
  replace (g - b - N.to_nat ck)%nat with (N.to_nat (N.of_nat g - bneed P0 - ck)) by (unfold b; lia). exact R.
Qed.
