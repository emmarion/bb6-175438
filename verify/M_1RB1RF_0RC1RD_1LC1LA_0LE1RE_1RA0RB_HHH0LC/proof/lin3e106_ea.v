From L3 Require Import b2_to_s3_walk c4_to_e30_gen d25_to_s5_absorb e17_to_e54_endl e21_to_e196_balance e22_to_e57_ev e25_to_e67_next
 e35_to_e702_origin e50_to_e54_e3end e51_to_z07_low e56_to_e71_step e63_to_e72_lev e77_to_e98_inst e98_frz0_to_wake e98_to_e106_ev e9_to_e16_pi
 r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Lia List Arith NArith ZArith Bool.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e35_kap lin3e76_res lin3e95_wake lin3e82_word lin3e107_cons
 lin3e17_word.
Import lin3e98_train lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e23_seq lin3e65_lock lin3e35_kap lin3e56_memo
 lin3e63_step lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e16_res lin3e21_res lin3e71_step lin3e9_unit lin3e50_sweep lin3e77_real
 lin3e95_odd lin3e95_end lin3e95_wake lin3e51_vseg lin3e51_wakef lin3c3_marker lin3e98_frz0 lin3e98_wake lin3e98_real lin3e82_word lin3e107_cons lin3e106_cons lin3e17_any
 lin3e98_case.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation cellsW := lin3s7_blk.cellsW.
Lemma ea_gen (A : Q * tape) L q0 hb w ns G0 P0 q V (g b h : nat) rr :
  okG w -> length w = q0 -> (1 <= idx w)%N -> (1 <= q)%nat -> (1 <= P0)%nat -> b = Nfz P0 ->
  A -[tm]->+ rden (FO q0 tE, stOf q0 hb (idx w), ns) L ([S0]^^G0 *> fzB P0 ([S0]^^g *> mk6 *> [S0]^^h *> rr)) ->
  wake_run (hdd hb) w G0 P0 q V -> (b <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  Z.of_nat h <= 4 * I + 28 ->
  exists X n1, okG X /\ length X = S q /\ ~ In pBp X /\ Ew X = 4 * I + 28 - Z.of_nat h + Z.of_nat (h mod 4) /\
    Z.of_N n1 + Z.of_N (cellsW X) = WkGen ns (cellsW w) (hdd hb) G0 P0 q0 q + Z.of_nat g + Z.of_nat h - Z.of_nat (h mod 4) /\
    A -[tm]->+ rden (FE (S q) t1, idx X, n1) L ([S0]^^(h mod 4) *> rr).
Proof.
  intros Hok HL H1 Hq HP0 Eb RA W Hg Hg4 I HI1 HI2 Hh HA.
  destruct (after_marker A L q0 hb w ns G0 P0 q V g b h rr Hok HL H1 Hq HP0 Eb RA W Hg Hg4 HI1 HI2 Hh)
    as (U & n & c & HU & LU & EU & C & (m & EC) & Width & R).
  fold I in EU. set (G := N.of_nat (h - c)).
  assert (EM : (G mod 4 = N.of_nat (h mod 4))%N).
  { replace h with ((h - c) + m * 4)%nat at 1 by lia. rewrite Nat.Div0.mod_add.
    unfold G. change 4%N with (N.of_nat 4). rewrite <- Nat2N.inj_mod. reflexivity. }
  destruct (jumpS [] (Forall_nil _) t1 (or_intror eq_refl) U G
     ltac:(intros ->; discriminate) ltac:(unfold G; lia))
    as (X & j & LX & EX & NB & HK & CX & RX).
  rewrite EM in EX, CX, RX. unfold G in EX, CX, RX. rewrite !Nat2N.id in RX.
  rewrite LU in LX. exists X, (N.of_nat (3 * j + n)).
  split; [exact (HK HU)|]. split; [exact LX|]. split; [exact NB|]. split; [lia|]. split; [lia|].
  rewrite (rden_E_cfg (S q) X _ L _ (HK HU) LX), Nat2N.id.
  eapply progress_evstep_trans; [exact R|apply RX].
Qed.
Theorem ea_odd_exact m0 l Ktop W0 r0 g h rr : (1 <= m0)%nat -> Nat.odd m0 = true -> RealL m0 l ->
  let p := lp l in let P0 := P0K (m0 + 2) in let nn := (kOf l - i0K (m0 + 2) - 1)%nat in
  let rhoa := rk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in let na := nk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Wa := Wk P0 (dK (m0 + 2)) (G0K (m0 + 2)) nn in
  let Gs := Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)) in
  let Fbs := e74_to_e91_irr.lin3e74_ctr.finalFb m0 l in
  let V := 16 * absIseg 0 (2 * p + 3) (Iw p (YsZ p (KfL p) Gs Fbs) (GK (m0 + 2) (kOf l - 1))) + 16 in
  let q := (4 * p + 11)%nat in let b := N.to_nat (bneed P0) in
  let A := lin3w_wipe.CHr (resN (LOd m0 l) [(na, Wa)]) Ktop W0 r0 in
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S P0) tE) rhoa rhoa + lin3m2_ahalf.cOv (S P0) + g)) *> mk6 *> [S0]^^h *> rr ->
  (b + 12 * q <= g)%nat -> ((g - b) mod 4 = 1)%nat ->
  let I := V - Z.of_nat (g - b) in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  Z.of_nat h <= 4 * I + 28 ->
  let K := WkGen (Z.to_N (cntZ p (KfL p) Gs Fbs) + 3) (cellsW (ZfO m0 l)) 1 (N.to_nat (gapEnd (m0 + 2) nn 4)) P0 (2 * p + 5) q in
  exists X n1, okG X /\ length X = S q /\ ~ In pBp X /\ Ew X = 4 * I + 28 - Z.of_nat h + Z.of_nat (h mod 4) /\
    Z.of_N n1 + Z.of_N (cellsW X) = K + Z.of_nat g + Z.of_nat h - Z.of_nat (h mod 4) /\
    A -[tm]->+ rden (FE (S q) t1, idx X, n1) (LbotO l) ([S0]^^(h mod 4) *> rr).
Proof.
  intros Hm Ho HR p P0 nn rhoa na Wa Gs Fbs V q b A HK HW Hrs Hg Hg4 I H1 H2 Hh HA K.
  pose proof (end_odd_law m0 l Ktop W0 r0 g (mk6 *> [S0]^^h *> rr) Hm Ho HR) as EL. cbv zeta in EL. specialize (EL HK HW Hrs).
  destruct (spec_odd m0 l Hm Ho HR) as (_ & Hok & Hi & HLn & _).
  pose proof (Nfz_real (m0 + 2) ltac:(clear - Hm;lia)) as ENf. fold P0 in ENf.
  apply (ea_gen A (LbotO l) (2 * p + 5) false (ZfO m0 l) _ _ P0 q V g b h rr
    Hok HLn Hi ltac:(unfold q; lia) ltac:(unfold P0, P0K; lia) ltac:(unfold b; lia)
    EL (proj2 (wake_odd_law m0 l Hm Ho HR)) ltac:(lia) Hg4 H1 H2 Hh HA).
Qed.
