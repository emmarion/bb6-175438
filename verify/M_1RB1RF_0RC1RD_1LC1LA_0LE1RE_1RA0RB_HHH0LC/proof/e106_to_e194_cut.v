(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require String.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc e12_to_e17_bval e17_to_e19_step e19_to_e21_chk
 e22_to_e55_even e25_to_e74_c0 e26_to_e485_digits e29_to_e67_alg e36_to_e78_old e48_to_e88_norm e50_to_e87_run e51_to_e111_item e51_to_e98_case
 e55_to_e63_step e56_to_e57_ev e77_to_perf_ta e86_to_e90_vfin e93_to_e612_life m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e106_ea.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e23_seq lin3e65_lock lin3e35_kap lin3e56_memo lin3e63_step
 lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e16_res lin3e21_res lin3e71_step lin3e9_unit lin3e50_sweep lin3e77_real
 lin3e95_odd lin3e95_end lin3e95_wake lin3e51_vseg lin3e51_wakef lin3c3_marker lin3e98_frz0 lin3e98_real lin3e82_word lin3e106_width lin3e106_cons
 lin3e88_norm lin3e17_word lin3s7_cells lin3e17_any lin3e98_case.
Local Open Scope Z_scope.
Section TK.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Lemma wnormK T (HT : T = tE \/ T = t1) : forall m w, (N.to_nat (nfrz w) <= m)%nat -> w <> [] -> 0 <= Ew w ->
  exists w' j, length w' = length w /\ Ew w' = Ew w /\ ~ In pBp w' /\ (okG w -> okG w') /\
    forall l n r, cfgR l n (regU U w) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (regU U w') (tc T *> r).
Proof.
  induction m as [|m IH]; intros w Hm Hne H0; destruct (rnd w) as [[w1 c] e] eqn:E;
    destruct (rnd_law w w1 c e E) as (L & EE & [(-> & Hb & EC) | (-> & EF & EC)]);
    try (exists w, 0%nat; repeat split; try assumption; try (intros; apply evstep_refl); tauto).
  - lia.
  - assert (Ec := no_carry w w1 c false Hne H0 E). subst c. cbn [b2z b2n] in *.
    destruct (IH w1 ltac:(lia) (ne_len w w1 Hne L) ltac:(lia)) as (w' & j & L' & E' & Hb' & HK' & R').
    exists w', (S j). split; [lia|]. split; [lia|]. split; [exact Hb'|].
    split; [intro Hok; apply HK'; replace w1 with (rw w) by (unfold rw; rewrite E; reflexivity); apply okG_rw, Hok|]. intros l n r.
    pose proof (wround U w T l n r HU HT w1 false false E) as R. cbn [addLast] in R.
    eapply evstep_trans; [apply progress_evstep; exact R|].
    replace (3 * S j + n)%nat with (3 * j + (3 + n))%nat by lia. apply R'.
Qed.
Lemma wjumpK T (HT : T = tE \/ T = t1) : forall k w, w <> [] -> 0 <= Ew w - 4 * Z.of_nat k ->
  exists w' j, length w' = length w /\ Ew w' = Ew w - 4 * Z.of_nat k /\ ~ In pBp w' /\ (okG w -> okG w') /\
    forall l n r, cfgR l n (regU U w) (tc T *> [S0]^^(4 * k) *> r) -[tm]->* cfgR l (3 * j + n) (regU U w') (tc T *> r).
Proof.
  induction k as [|k IH]; intros w Hne H0.
  - destruct (wnormK T HT (N.to_nat (nfrz w)) w (le_n _) Hne ltac:(lia)) as (w' & j & L & E & Hb & HK & R).
    exists w', j. repeat split; try assumption; try lia.
  - destruct (wnormK T HT (N.to_nat (nfrz w)) w (le_n _) Hne ltac:(lia)) as (w0 & j0 & L0 & E0 & Hb0 & HK0 & R0).
    assert (Hne0 := ne_len w w0 Hne L0).
    destruct (rnd w0) as [[w1 c] e] eqn:E.
    destruct (rnd_law w0 w1 c e E) as (L1 & EE & [(-> & _ & EC) | (-> & EF & _)]).
    + assert (Ec := no_carry w0 w1 c true Hne0 ltac:(lia) E). subst c. cbn [b2z b2n] in *.
      destruct (IH w1 (ne_len w0 w1 Hne0 L1) ltac:(lia)) as (w' & j & L' & E' & Hb' & HK' & R').
      exists w', (j + 1 + j0)%nat. split; [lia|]. split; [lia|]. split; [exact Hb'|].
      split; [intro Hok; apply HK'; replace w1 with (rw w0) by (unfold rw; rewrite E; reflexivity); apply okG_rw, HK0, Hok|]. intros l n r.
      replace (4 * S k)%nat with (4 + 4 * k)%nat by lia. rewrite lpow_add, Str_app_assoc.
      pose proof (wround U w0 T l (3 * j0 + n) ([S0]^^(4 * k) *> r) HU HT w1 false true E) as R1. cbn [addLast] in R1.
      eapply evstep_trans; [apply R0|]. eapply evstep_trans; [apply progress_evstep; exact R1|].
      replace (3 * (j + 1 + j0) + n)%nat with (3 * j + (3 + (3 * j0 + n)))%nat by lia. apply R'.
    + exfalso. destruct (bfree_or_split w0) as [Hb | (u & v & -> & _)].
      * destruct (rndc_law w0 true w1 c false Hb E) as (_ & Hf & _). discriminate.
      * apply Hb0. apply in_or_app. right. left. reflexivity.
Qed.
Lemma jumpK T (HT : T = tE \/ T = t1) w G : w <> [] -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists X j, length X = length w /\ Ew X = Ew w - Z.of_N G + Z.of_N (G mod 4) /\ ~ In pBp X /\ (okG w -> okG X) /\
    forall l n rr, cfgR l n (regU U w) (tc T *> [S0]^^(N.to_nat G) *> rr) -[tm]->*
                   cfgR l (3 * j + n) (regU U X) (tc T *> [S0]^^(N.to_nat (G mod 4)) *> rr).
Proof.
  intros Hne H0. pose proof (N.div_mod G 4 ltac:(lia)) as ED. pose proof (N.mod_lt G 4 ltac:(lia)) as HM.
  set (k := N.to_nat (G / 4)).
  assert (EG : N.to_nat G = (4 * k + N.to_nat (G mod 4))%nat) by (unfold k; lia).
  destruct (wjumpK T HT k w Hne ltac:(unfold k; lia)) as (X & j & L & E & Hb & HK & R).
  exists X, j. split; [exact L|]. split; [unfold k in E; lia|]. split; [exact Hb|]. split; [exact HK|]. intros l n rr.
  rewrite EG, lpow_add, Str_app_assoc. apply R.
Qed.
End TK.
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
  pose proof (Nat.mod_upper_bound h 4 ltac:(clear;lia)) as HM.
  destruct (jumpK [] (Forall_nil _) t1 (or_intror eq_refl) Z1 g1 HZ1 ltac:(rewrite EM; unfold g1; (clear - A4 A5 A6 EM HA HG Hh I g1 q; lia))) as (X & j & LX & EX & NB & HK & R2).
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
  rewrite !length_app, !lpow_length in R2. rewrite HL, A1 in R2. cbn [length tc hc mk6] in R2. clear - HG R2;lia.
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
End lin3e106_ea.

Module lin3e190_merge.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e93_sweep lin3e82_word lin3e17_any lin3e15_psi lin3r20_round lin3e107_cfold
 lin3e88_law lin3r19_jump lin3e9_unit lin3r20_jumpc lin3e88_dec lin3e88_norm.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition scene F s l n g r :=
 cfgR l n (enc (fst (phiFN F s)))
 (tc (snd (phiFN F s)) *> [S0]^^g *> r).
Definition mass F s n g := n + cellsFN F s + g.
Definition offset F s g := (psi F s-Z.of_nat g)%Z.
Lemma catchup F s t l n m g h r : famOK F -> (s<=maxSN F)%N -> (t<=s)%N ->
 offset F s g = offset F t h -> mass F s n g = mass F t m h ->
 scene F s l n g r -[tm]->* scene F t l m h r.
Proof.
 intros A S0 H V M.
 pose proof (used_psi F s (s-t) A S0 ltac:(lia)) as U.
 replace (s-(s-t))%N with t in U by lia. unfold offset in V.
 destruct (phi_jump_N F s (s-t) (N.of_nat g) l n r A S0 ltac:(lia) ltac:(lia)) as [j [_ R]].
 rewrite Nat2N.id in R. replace (s-(s-t))%N with t in R by lia.
 replace (N.to_nat (N.of_nat g - usedFN F s (s-t))) with h in R by lia.
 unfold mass in M. unfold psi in V.
 replace (3*N.to_nat (s-t)+n) with m in R by lia.
 exact (without_counter _ _ _ _ R).
Qed.
Definition packet k A W l n g r := cfgK k A W l n ([S0]^^g *> r).
Definition full k A W n g := n + cl k A W + g.
Definition room W g := 12*List.length W <= g /\ (12*Z.of_nat (List.length W) <= Ew W)%Z.
Lemma settle k A W n g : hok A=true -> W<>[] -> room W g ->
 exists Y m h, okG Y /\ (1<=idx Y)%N /\ List.length Y=List.length W /\
 (Ew Y - Z.of_nat h = Ew W - Z.of_nat g)%Z /\
 full k A Y m h = full k A W n g /\
 forall l r, packet k A W l n g r -[tm]->* packet k A Y l m h r.
Proof.
 intros H X [G B].
 pose proof (fun l r => norm_run _ _ _ _ l n r H (inOK_k k W X) X B) as M.
 destruct (M 0inf 0inf) as [_ [OK [J [L [E [C [D _]]]]]]].
 set (j := tnorm (3*List.length W) W) in *.
 set (Y := itw j W) in *.
 set (u := lin3e88_pure.ckW W Y) in *.
 assert (R: forall l r, packet k A W l n g r -[tm]->*
    packet k A Y l (3*j+n) (g-u) r).
 { intros l r. unfold packet,cfgK.
   replace g with (u+(g-u)) at 1 by lia. rewrite zeros_add.
   exact (proj1 (M l ([S0]^^(g-u) *> r))). }
 exists Y,(3*j+n),(g-u). repeat split;try assumption;try lia.
 pose proof (conserve_K k A W n ([S0]^^g) k A Y (3*j+n) ([S0]^^(g-u)) R) as Q.
 rewrite !lin3e107_cons.len_p1 in Q. exact Q.
Qed.
Definition normal (A:list nat) q T := match A with [] => FE q T | _ => FO q T end.
Definition degree (A:list nat) q w :=
 match A with [] => idx w | a::_ => stOf q (Nat.eqb a 0) (idx w) end.
Definition bias (A:list nat) q T :=
 let F := normal A q T in
 match A with
 | [] => (2 * Z.of_nat q - Z.of_N (baseF F))%Z
 | a::_ => Kc F (regN (Nat.eqb a 0))
 end.
Lemma identify A q T w : hok A=true -> okG w -> List.length w=q -> (1<=idx w)%N ->
 T=tE \/ T=t1 ->
 let F := normal A q T in let s := degree A q w in
 famOK F /\ (s<=maxSN F)%N /\ phiFN F s = ((2::A)++dg w++[0],T) /\
 psi F s = (Ew w + bias A q T)%Z.
Proof.
 intros H G L J HT. destruct (okG_blk w G) as [_ [U X]]. rewrite L in U,X.
 destruct A as [|a [|b A]]; [| |discriminate].
 - pose proof (psi_fam_G (FE q T) (idx w) HT ltac:(cbn [maxSN];lia) U) as E.
   unfold offF in E. cbn [levF rrF hdF isOdd] in E. rewrite X,Ew_Ev in E.
   cbn [normal degree bias]. split; [exact HT|]. split; [cbn [maxSN];lia|]. split.
   + cbn [phiFN]. rewrite <-lin3d31_orbit.phiE_N. unfold phiE. rewrite <-blkN_eq,N2Nat.id,X. reflexivity.
   + lia.
 - assert (a=hdd (a=?0)) by (destruct a as [|[|a]]; [reflexivity|reflexivity|discriminate]).
   set (b := (a=?0)) in *. set (i := stOf q b (idx w)) in *.
   destruct (stOf_spec q b _ U J) as [D [R [O M]]]. fold i in D,R,O,M.
   assert (P:rrF (FO q T) i=idx w) by exact R.
   pose proof (psi_fam_G (FO q T) i HT M ltac:(rewrite P;exact U)) as E.
   rewrite P in E. cbn [levF] in E. rewrite X,Ew_Ev in E.
   pose proof (stOf_phi q b _ U J) as Y. fold i in Y. rewrite X,<-H0 in Y.
   cbn [normal degree bias]. fold b i. split; [exact HT|]. split; [exact M|]. split.
   + exact (f_equal (fun z=>(z,T)) Y).
   + unfold Kc. change (offF (FO q t1) i) with (offF (FO q T) i) in O.
     change (hdF (FO q t1) i) with (hdF (FO q T) i) in D.
     rewrite D,O in E. cbn [offR levF isOdd] in E |- *. lia.
Qed.
Definition data k A q V B W n g :=
 W<>[] /\ hok A=true /\ List.length W=q /\ room W g /\
 (Ew W - Z.of_nat g = V)%Z /\ full k A W n g = B.
Theorem discard k A q V B W n g l r : k<>KV -> data k A q V B W n g ->
 let F := normal A q (kT k) in
 exists s m h, famOK F /\ (s<=maxSN F)%N /\
 offset F s h = (V + bias A q (kT k))%Z /\ mass F s m h = B /\
 packet k A W l n g r -[tm]->* scene F s l m h r.
Proof.
 intros K [N [H [L [G [P E]]]]] F.
 destruct (settle k _ _ n _ H N G) as (Y & m & h & OK & J & LY & EY & MY & R).
 assert (T:kT k=tE \/ kT k=t1) by (destruct k;cbn;auto).
 rewrite L in LY. destruct (identify _ _ _ _ H OK LY J T) as [U [D [X Z]]].
 fold F in U,D,X,Z. exists (degree A q Y),m,h. split; [exact U|]. split; [exact D|].
 split; [unfold offset;lia|].
 assert (Q:isV k=false) by (destruct k;cbn;congruence).
 split.
 - unfold mass,cellsFN. rewrite X. unfold full,cl in MY,E. rewrite Q in MY,E.
   rewrite <- E,<- MY. reflexivity.
 - unfold scene. rewrite X. specialize (R l r). unfold packet,cfgK in R |- *. rewrite Q in R |- *. exact R.
Qed.
End lin3e190_merge.

Module lin3e191_boundary.
Import lin3r_rules lin3b1_jump lin3r13_psi lin3e93_sweep lin3r19_jump lin3e190_merge.
Local Open Scope N_scope. Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition cutoff F t h U :=
 (t <= maxSN F)%N /\ offset F t h = U /\
 (t = 0%N \/ (psi F (t-1) < U)%Z).
Lemma land F t h U s m b l r B : famOK F -> cutoff F t h U ->
 (s<=maxSN F)%N -> offset F s b=U -> mass F s m b=B ->
 scene F s l m b r -[tm]->* scene F t l (B-(cellsFN F t+h)) h r.
Proof.
 intros K [L [E H]] S0 P Q.
 assert (A:(t<=s)%N).
 { destruct (N.le_gt_cases t s);auto. destruct H as [H|H];[lia|].
   pose proof (psi_mono F (t-1) (t-1-s) K ltac:(lia) ltac:(lia)) as T.
   replace (t-1-(t-1-s))%N with s in T by lia. unfold offset in P. lia. }
 apply catchup;try assumption; [congruence|].
 unfold offset,psi in P,E. unfold mass in Q |- *. lia.
Qed.
Theorem converge k A q V B W n g l r t h :
 k<>KV -> data k A q V B W n g ->
 let F := normal A q (kT k) in
 cutoff F t h (V+bias A q (kT k))%Z ->
 packet k A W l n g r -[tm]->* scene F t l (B-(cellsFN F t+h)) h r.
Proof.
 intros K D F H. destruct (discard _ _ _ _ _ _ _ _ l r K D)
 as (s & m & b & OK & L & E & M & P).
 eapply evstep_trans;[exact P|]. exact (land _ _ _ _ _ _ _ _ _ _ OK H L E M).
Qed.
Import String.
Local Open Scope string_scope.
End lin3e191_boundary.

Module lin3e194_cut.
Import lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e191_boundary.
Local Open Scope nat_scope. Local Open Scope N_scope.
Fixpoint seek F (U:Z) (fuel:nat) (lo hi:N) :=
 match fuel with
 | O => hi
 | S k => let m := (lo+hi)/2 in
   if (U <=? psi F m)%Z then seek F U k lo m else seek F U k (m+1) hi
 end.
Definition stopAt F U := seek F U (N.to_nat (N.size (maxSN F))) 0 (maxSN F).
Definition remGap F U := Z.to_nat (psi F (stopAt F U)-U).
Definition deficit F (U:Z) := (U-psi F 0)%Z.
Lemma seek_spec F U fuel : forall lo hi, lo<=hi -> hi-lo < 2^N.of_nat fuel ->
 (lo=0 \/ (psi F (lo-1)<U)%Z) -> (U<=psi F hi)%Z ->
 let j := seek F U fuel lo hi in
 j<=hi /\ (U<=psi F j)%Z /\ (j=0 \/ (psi F (j-1)<U)%Z).
Proof.
 induction fuel as [|k IH];intros lo hi L W A B.
 - change (hi-lo<1) in W. replace lo with hi in * by lia. cbn [seek]. auto using N.le_refl.
 - rewrite Nat2N.inj_succ,N.pow_succ_r' in W.
   pose proof (N.div_mod (lo+hi) 2 ltac:(discriminate)).
   pose proof (N.mod_lt (lo+hi) 2 ltac:(discriminate)).
   cbn [seek]. destruct (Z.leb_spec U (psi F ((lo+hi)/2))) as [C|C].
   + destruct (IH lo ((lo+hi)/2) ltac:(clear - H L;lia) ltac:(clear - H L W;lia) A C) as [J R].
     split;[(clear - H J L;lia)|exact R].
   + assert (lo<hi) by (destruct (N.eq_dec lo hi);[replace ((lo+hi)/2) with hi in C by (clear - H e;lia)|];lia).
     apply IH;try lia. right. replace ((lo+hi)/2+1-1) with ((lo+hi)/2) by (clear - H H1;lia). exact C.
Qed.
Lemma stop_spec F U : (U<=psi F (maxSN F))%Z ->
 cutoff F (stopAt F U) (remGap F U) U.
Proof.
 intro H. assert (W:maxSN F - 0 < 2^N.of_nat (N.to_nat (N.size (maxSN F)))).
 { rewrite N.sub_0_r,N2Nat.id. apply N.size_gt. }
 destruct (seek_spec F U _ _ _ (N.le_0_l _) W (or_introl eq_refl) H) as (B & E & A).
 fold (stopAt F U) in B,E,A. split;[exact B|]. split;[unfold offset,remGap;lia|exact A].
Qed.
Lemma increasing F i j : famOK F -> j<=maxSN F -> i<=j -> (psi F i<=psi F j)%Z.
Proof.
 intros K J I. pose proof (psi_mono F j (j-i) K J ltac:(lia)) as A.
 replace (j-(j-i)) with i in A by lia. exact A.
Qed.
Lemma cutoff_le F U j h i : famOK F -> cutoff F j h U -> (U<=psi F i)%Z -> j<=i.
Proof.
 intros K (B & E & A) I. destruct (N.le_gt_cases j i);auto.
 destruct A;[lia|]. pose proof (increasing F i (j-1) K ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem exact_stop F U : famOK F -> (U<=psi F (maxSN F))%Z ->
 let j:=stopAt F U in let h:=remGap F U in
 cutoff F j h U /\
 (Z.of_N (usedFN F j j) - Z.of_nat h = deficit F U)%Z /\
 (j=0 \/ (1<=j /\ N.of_nat h < usedFN F j 1)).
Proof.
 intros K B j h. pose proof (stop_spec _ _ B) as C. split;[exact C|].
 fold j h in C. destruct C as (L & E & A). unfold offset in E.
 pose proof (used_psi F j j K L (N.le_refl _)) as D. rewrite N.sub_diag in D.
 split;[unfold deficit;lia|]. destruct (N.eq_dec j 0);[auto|].
 pose proof (used_psi F j 1 K L ltac:(lia)). lia.
Qed.
End lin3e194_cut.
