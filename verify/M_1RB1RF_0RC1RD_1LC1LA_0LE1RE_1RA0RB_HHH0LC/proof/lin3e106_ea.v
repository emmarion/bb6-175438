From L3 Require Import b2_to_s3_walk c4_to_e30_gen d25_to_s5_absorb e17_to_e54_endl e21_to_e196_balance e22_to_e57_ev e25_to_e67_next
 e35_to_e702_origin e50_to_e54_e3end e51_to_z07_low e56_to_e71_step e63_to_e72_lev e77_to_e98_inst e98_frz0_to_wake e98_to_e106_ev e9_to_e16_pi
 r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e35_kap lin3e76_res lin3e95_wake lin3e82_word lin3e106_width
 lin3e17_word.
Import lin3e98_train lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e23_seq lin3e65_lock lin3e35_kap lin3e56_memo
 lin3e63_step lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e16_res lin3e21_res lin3e71_step lin3e9_unit lin3e50_sweep lin3e77_real
 lin3e95_odd lin3e95_end lin3e95_wake lin3e51_vseg lin3e51_wakef lin3c3_marker lin3e98_frz0 lin3e98_real lin3e82_word lin3e106_width lin3e106_cons lin3e17_any
 lin3e98_case.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem ea_lawK Z G (h : nat) : Z <> [] -> (G mod 4 = 1)%N ->
  let q := length Z in let I := Ew Z - Z.of_N G in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  Z.of_nat h <= 4 * I + 28 ->
  exists X k, okG X /\ length X = S q /\ ~ In pBp X /\ Ew X = 4 * I + 28 - Z.of_nat h + Z.of_nat (h mod 4) /\
    forall l n r, cfgR l n (regP [] Z) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^h *> r) -[tm]->*
                  cfgR l (3 * k + n) (regP [] X) (tc t1 *> [S0]^^(h mod 4) *> r).
Proof.
  intros Hne HG q I H1 H2 Hh HA.
  destruct (win_law Z G h Hne HG H1 H2 Hh) as (Z1 & k1 & c & A1 & A2 & A3 & A4 & A5 & (m & A6) & R1). fold q I in A3, A4, A5.
  assert (HZ1 : Z1 <> []) by (intro E0; rewrite E0 in A3; discriminate).
  set (g1 := N.of_nat (h - c)).
  assert (EM : (g1 mod 4 = N.of_nat (h mod 4))%N).
  { assert (E : (h mod 4 = (h - c) mod 4)%nat).
    { replace h with ((h - c) + m * 4)%nat at 1 by lia. apply Nat.Div0.mod_add. }
    rewrite E. unfold g1. change 4%N with (N.of_nat 4). rewrite <- Nat2N.inj_mod. reflexivity. }
  destruct (jumpS [] (Forall_nil _) t1 (or_intror eq_refl) Z1 g1 HZ1 ltac:(rewrite EM; unfold g1; (clear - A4 A5 A6 EM HA HG Hh I g1 q; lia))) as (X & j & LX & EX & NB & HK & _ & R2).
  rewrite EM in EX, R2. rewrite Nat2N.id in R2. unfold g1 in EX, R2. rewrite Nat2N.id in R2.
  exists X, (j + k1)%nat. split; [exact (HK A1)|]. split; [(clear - A3 HG LX g1 q; lia)|]. split; [exact NB|]. split; [(clear - A4 A5 EX HG Hh I g1 q; lia)|].
  intros l n r. eapply evstep_trans; [apply R1|]. replace (3 * (j + k1) + n)%nat with (3 * j + (3 * k1 + n))%nat by (clear; lia). apply R2.
Qed.
Local Notation cellsW := lin3s7_blk.cellsW.
Theorem ea_rdenK q Z n G h : okG Z -> length Z = q -> (1 <= q)%nat -> (G mod 4 = 1)%N ->
  let I := Ew Z - Z.of_N G in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * N.of_nat q + 28 <= h)%N ->
  Z.of_N h <= 4 * I + 28 ->
  exists X n1, okG X /\ length X = S q /\ ~ In pBp X /\ Ew X = 4 * I + 28 - Z.of_N h + Z.of_N (h mod 4) /\
    (n + cellsW Z + G + h = n1 + cellsW X + h mod 4)%N /\
    forall l r, rden (FE q t1, idx Z, n) l ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->*
                rden (FE (S q) t1, idx X, n1) l ([S0]^^(N.to_nat (h mod 4)) *> r).
Proof.
  intros Hok HL Hq HG I H1 H2 Hh HA.
  assert (Hne : Z <> []) by (intro E0; subst Z; cbn in HL; lia).
  pose proof (ea_lawK Z G (N.to_nat h) Hne HG) as WL. cbv zeta in WL. rewrite HL in WL. fold I in WL.
  destruct (WL H1 H2 ltac:(lia) ltac:(lia)) as (X & k & A0 & A1 & A2 & A3 & R).
  assert (EM : (N.to_nat h mod 4)%nat = N.to_nat (h mod 4)).
  { change 4%nat with (N.to_nat 4). rewrite <- N2Nat.inj_mod. reflexivity. }
  rewrite EM in A3, R.
  assert (R' : forall l r, rden (FE q t1, idx Z, n) l ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->*
                rden (FE (S q) t1, idx X, N.of_nat (3 * k + N.to_nat n)) l ([S0]^^(N.to_nat (h mod 4)) *> r)).
  { intros l r. rewrite (rden_E_cfg q Z n l _ Hok HL), (rden_E_cfg (S q) X _ l _ A0 A1), Nat2N.id. exact (R l (N.to_nat n) r). }
  exists X, (N.of_nat (3 * k + N.to_nat n)). split; [exact A0|]. split; [exact A1|]. split; [exact A2|]. split; [(clear - A3 HG I;lia)|].
  split; [|exact R'].
  assert (R2 : forall l r, cfgR l (N.to_nat n) (regP [] Z) ((tc t1 ++ [S0]^^(N.to_nat G) ++ mk6 ++ [S0]^^(N.to_nat h)) *> r) -[tm]->*
                           cfgR l (3 * k + N.to_nat n) (regP [] X) ((tc t1 ++ [S0]^^(N.to_nat (h mod 4))) *> r)).
  { intros l r. rewrite !Str_app_assoc. exact (R l (N.to_nat n) r). }
  apply width_cfgR in R2. rewrite (rl_regP [] Z eq_refl), (rl_regP [] X eq_refl) in R2.
  rewrite !length_app, !lpow_length in R2. rewrite HL, A1 in R2. cbn [length tc hc mk6] in R2. clear - R2;lia.
Qed.
Definition WkGen (ns cw : N) (hd G0 P0 q0 q : nat) : Z :=
  Z.of_N ns + Z.of_N cw + Z.of_nat hd + Z.of_nat G0 + 6 * Z.of_nat q0 + 6 * Z.of_nat P0 + Z.of_N (kapG 2 P0) + 19 - 6 * Z.of_nat q.
Theorem wake_tok q0 hb w ns G0 P0 (g b : nat) q Z n' ck V : okG w -> length w = q0 -> (1 <= idx w)%N -> (1 <= P0)%nat -> b = Nfz P0 ->
  okG Z -> length Z = q -> Ew Z + Z.of_N ck = V -> (b + N.to_nat ck <= g)%nat ->
  (forall l r, rden (FO q0 tE, stOf q0 hb (idx w), ns) l ([S0]^^G0 *> fzB P0 ([S0]^^g *> r)) -[tm]->+
               rden (FE q t1, idx Z, n') l ([S0]^^(g - b - N.to_nat ck) *> r)) ->
  Z.of_N n' + Z.of_N (cellsW Z) = WkGen ns (cellsW w) (hdd hb) G0 P0 q0 q + Z.of_nat b + Z.of_N ck /\
  3 * Z.of_N (idx Z) + Z.of_N n' = V + 2 * Z.of_nat q + WkGen ns (cellsW w) (hdd hb) G0 P0 q0 q + Z.of_nat b.
Proof.
  intros Hok HL H1 HP0 Eb HokZ HLZ HV Hg R.
  pose proof (wake_width q0 hb w ns G0 P0 g q Z n' (g - b - N.to_nat ck) Hok HL H1 HokZ HLZ R) as EQ1.
  pose proof (Nfz_kap P0 HP0) as K1.
  assert (E1 : Z.of_N n' + Z.of_N (cellsW Z) = WkGen ns (cellsW w) (hdd hb) G0 P0 q0 q + Z.of_nat b + Z.of_N ck).
  { unfold WkGen. subst b. lia. }
  split; [exact E1|].
  destruct (okG_blk Z HokZ) as (Hf & _ & _). pose proof (idx3 Z Hf) as E3. rewrite Ew_Ev, HLZ in E3. lia.
Qed.
Lemma ea_gen (A : Q * tape) L q0 hb w ns G0 P0 q V (g b h : nat) rr :
  okG w -> length w = q0 -> (1 <= idx w)%N -> (1 <= q)%nat -> (1 <= P0)%nat -> b = Nfz P0 ->
  A -[tm]->+ rden (FO q0 tE, stOf q0 hb (idx w), ns) L ([S0]^^G0 *> fzB P0 ([S0]^^g *> mk6 *> [S0]^^h *> rr)) ->
  (exists Z n' ck, okG Z /\ length Z = q /\ Ew Z + Z.of_N ck = V /\ (ck <= 12 * N.of_nat q)%N /\ (ck mod 4 = 0)%N /\
     forall l r, rden (FO q0 tE, stOf q0 hb (idx w), ns) l ([S0]^^G0 *> fzB P0 ([S0]^^g *> r)) -[tm]->+
                 rden (FE q t1, idx Z, n') l ([S0]^^(g - b - N.to_nat ck) *> r)) ->
  (b + 12 * q <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  Z.of_nat h <= 4 * I + 28 ->
  exists X n1, okG X /\ length X = S q /\ ~ In pBp X /\ Ew X = 4 * I + 28 - Z.of_nat h + Z.of_nat (h mod 4) /\
    Z.of_N n1 + Z.of_N (cellsW X) = WkGen ns (cellsW w) (hdd hb) G0 P0 q0 q + Z.of_nat g + Z.of_nat h - Z.of_nat (h mod 4) /\
    A -[tm]->+ rden (FE (S q) t1, idx X, n1) L ([S0]^^(h mod 4) *> rr).
Proof.
  intros Hok HL H1 Hq HP0 Eb RA (Z & n' & ck & HokZ & HLZ & HV & Hck & Hm & R) Hg Hg4 I HI1 HI2 Hh HA.
  destruct (wake_tok q0 hb w ns G0 P0 g b q Z n' ck V Hok HL H1 HP0 Eb HokZ HLZ HV ltac:(lia) R) as [EQ1 _].
  set (G := N.of_nat (g - b - N.to_nat ck)).
  assert (HG : (G mod 4 = 1)%N).
  { pose proof (N.div_mod ck 4 ltac:(lia)) as ED. rewrite Hm in ED.
    assert (E : ((g - b) mod 4 = (g - b - N.to_nat ck) mod 4)%nat).
    { replace (g - b)%nat with ((g - b - N.to_nat ck) + N.to_nat (ck / 4) * 4)%nat at 1 by (clear - ED Eb HLZ Hck Hg Hm Hq; lia). apply Nat.Div0.mod_add. }
    unfold G. change 4%N with (N.of_nat 4). rewrite <- Nat2N.inj_mod, <- E, Hg4. reflexivity. }
  assert (EI : Ew Z - Z.of_N G = I) by (unfold I, G; (clear - G HG HV Hm; lia)).
  pose proof (ea_rdenK q Z n' G (N.of_nat h) HokZ HLZ Hq HG) as EA. cbv zeta in EA. rewrite EI in EA.
  destruct (EA HI1 HI2 ltac:((clear - Hh; lia)) ltac:((clear - HA I; lia))) as (X & n1 & A0 & A1 & A2 & A3 & A4 & R2).
  assert (EM : (N.of_nat h mod 4 = N.of_nat (h mod 4))%N) by (change 4%N with (N.of_nat 4); rewrite <- Nat2N.inj_mod; reflexivity).
  rewrite EM in A3, A4, R2.
  exists X, n1. split; [exact A0|]. split; [exact A1|]. split; [exact A2|]. split; [rewrite A3; (clear - I; lia)|].
  split; [unfold G in A4; (clear - A4 EI EQ1 Eb G HG HLZ HV Hck Hg I; lia)|].
  eapply progress_evstep_trans; [eapply progress_trans; [exact RA|apply R]|].
  specialize (R2 L rr). unfold G in R2. rewrite !Nat2N.id in R2. exact R2.
Qed.
Theorem ea_odd_exact m0 l Fb0 Ktop W0 r0 g h rr : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l ->
  let p := lp l in let P0 := P0K (m0 + 2) in let nn := (kOf l - i0K (m0 + 2) - 1)%nat in
  let rhoa := rk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in let na := nk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Wa := Wk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Gs := Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)) in
  let Fbs := FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l) in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YsZ p (KfL p) Gs Fbs) (GK (m0 + 2) (kOf l - 1))) + 16 in
  let q := (4 * p + 11)%nat in let b := N.to_nat (bneed P0) in
  let A := lin3w_wipe.CHr (resN (LOd m0 l Fb0) [(na, Wa)]) Ktop W0 r0 in
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> mk6 *> [S0]^^h *> rr ->
  (b + 12 * q <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  Z.of_nat h <= 4 * I + 28 ->
  let K := WkGen (Z.to_N (cntZ p (KfL p) Gs Fbs) + 3) (cellsW (ZfO m0 l Fb0)) 1 (N.to_nat (gapEnd (m0 + 2) nn 4)) P0 (2 * p + 5) q in
  exists X n1, okG X /\ length X = S q /\ ~ In pBp X /\ Ew X = 4 * I + 28 - Z.of_nat h + Z.of_nat (h mod 4) /\
    Z.of_N n1 + Z.of_N (cellsW X) = K + Z.of_nat g + Z.of_nat h - Z.of_nat (h mod 4) /\
    A -[tm]->+ rden (FE (S q) t1, idx X, n1) (LbotO l) ([S0]^^(h mod 4) *> rr).
Proof.
  intros Hm Ho HR p P0 nn rhoa na Wa Gs Fbs V q b A HK HW Hrs Hg Hg4 I H1 H2 Hh HA K.
  pose proof (end_odd_law m0 l Fb0 Ktop W0 r0 g (mk6 *> [S0]^^h *> rr) Hm Ho HR) as EL. cbv zeta in EL. specialize (EL HK HW Hrs).
  destruct (spec_odd m0 l Hm Ho HR Fb0) as (_ & Hok & Hi & HLn & _).
  pose proof (Nfz_real (m0 + 2) ltac:(clear - Hm;lia)) as ENf. fold P0 in ENf.
  pose proof (wake_odd_law m0 l Fb0 (Z.to_N (cntZ (lp l) (KfL (lp l)) Gs Fbs) + 3)%N (N.of_nat g) Hm Ho HR) as WL. cbv zeta in WL.
  destruct (WL ltac:(fold P0 p; unfold b, q in Hg; (clear - Hg P0 p;lia))) as (Z & n' & ck & B1 & B2 & B3 & B4 & B5 & B6 & B7 & R).
  apply (ea_gen A (LbotO l) (2 * p + 5) false (ZfO m0 l Fb0) _ _ P0 q V g b h rr Hok HLn Hi ltac:(unfold q; (clear - Hg b p q; lia)) ltac:(unfold P0, P0K; (clear - Hg b p q; lia)) ltac:(unfold b; (clear - ENf Hg P0 b p q; lia)) EL); try assumption.
  exists Z, n', ck. split; [exact B1|]. split; [exact B3|]. split; [exact B4|]. split; [exact B5|]. split; [exact B6|].
  intros l0 r. specialize (R l0 r). rewrite Nat2N.id in R.
  replace (g - b - N.to_nat ck)%nat with (N.to_nat (N.of_nat g - bneed P0 - ck)) by (unfold b; (clear - P0; lia)). exact R.
Qed.
