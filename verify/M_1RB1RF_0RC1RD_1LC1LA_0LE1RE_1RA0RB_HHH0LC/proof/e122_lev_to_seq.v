(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d26_to_e65_const e101_to_e121_lev e109_to_e112_eb e22_to_e122_dig e22_to_e55_even e25_to_e74_c0 e54_to_e121_law e55_to_e63_step
 e56_to_e57_ev e67_to_e72_word e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e77_to_perf_ta e98_to_e130_ind.
From L3 Require lin3e122_poly.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e122_lev.
Import Znumtheory Zpow_facts lin3e98_inst lin3e109_num lin3k_phi lin3e16_child lin3e23_seq lin3e65_const lin3e69_lci lin3e35_kap lin3e56_memo
 lin3e63_step lin3e67_step lin3e36_res lin3e71_step lin3e51_wakef lin3e106_kc lin3e106_ev lin3e76_num lin3e70_step lin3e101_hand lin3e109_cst
 lin3e112_eb lin3e122_dig.
Local Open Scope Z_scope.
Module QP := lin3e109_poly.
Module QT := lin3e122_poly.
Section E.
Variables (m0 : nat) (l : Lv) (Fb : N).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Hypothesis HF : FbReal m0 l Fb.
Theorem land_even :
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka)%nat in
  let V := VE m0 l Fb in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let I := V - (g - b) in let D := 4 * 4 ^ Z.of_nat q in
  let Lam := LamE m0 l (Z.to_nat g) I in
  let a := aL m0 in let Fi := 16 ^ Z.of_nat (lin3e63_step.kOf l - 2) in let X := (3 * a + 1) * Fi in
  let T := Lam - D - 3 * Z.of_nat q - 3 in
  225 * T = QT.T225 X Fi a /\ TL q true Lam = T /\ 26 * D <= 100 * T /\ 100 * T <= 31 * D /\ T mod 4 = 0 /\
  Z.divide (4 ^ Z.of_nat (m0 + 6)) (15 * (T / 4) + 940 * 4 ^ Z.of_nat (S m0) + 74) /\
  DigOK q (T / 4) /\ LandDig q true Lam /\ LandOK q Lam.
Proof using Hm He HR HF.
  intros ka p P0 nn V q b g I D Lam a Fi X T.
  destruct (eb_arith m0 l Fb Hm He HR HF) as (_ & _ & _ & _ & _ & Hg0 & _ & _). fold ka nn g in Hg0.
  destruct (re_basic m0 l Hm He HR) as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & _ & FT & K100 & EP0 & EA4).
  pose proof (re_g m0 l Hm He HR) as Eg. fold ka nn g in Eg.
  destruct (re_GK m0 l Hm He HR) as [_ Gb]. fold ka in Gb.
  pose proof (re_V m0 l Hm He HR Fb HF) as EV. fold V in EV.
  pose proof (re_b m0 l Hm He HR) as Eb. fold ka P0 b in Eb.
  pose proof HR as (_ & HN & HL & _).
  pose proof (lin3e106_ev.tA_even m0 l Hm He HR Fb HF) as TE.
  destruct (lin3e76_num.atoms m0 l Hm He HN HL) as (A1 & _ & A3 & _ & _ & A6 & _).
  pose proof (lin3e76_num.EV1_15 m0 l Hm He HN HL) as E1. pose proof (lin3e76_num.EV2_15 m0 l Hm He HN HL) as E2.
  fold a Fi X in Pa, A5, EP, F1, XF, XA, Eg, Gb, EV, Eb, EA4, TE, A6, E1, E2. fold p in Pa, Kp, EP, TE, A1, A3, A6, E1, E2.
  assert (Ha : 0 <= a) by (clear - A5; lia).
  assert (Eq : Z.of_nat q = 184 * a + 59) by (unfold q; clear - Pa; lia).
  assert (EaS : aL (S m0) = 4 * a + 1) by (unfold a, aL; cbn [Lp]; clear; lia).
  assert (EFk : 16 ^ Z.of_nat (lin3e63_step.kOf l - 1) = 16 * Fi).
  { unfold Fi. replace (Z.of_nat (lin3e63_step.kOf l - 1)) with (Z.succ (Z.of_nat (lin3e63_step.kOf l - 2))) by (clear - K100; lia). rewrite Z.pow_succ_r by (clear; lia). reflexivity. }
  rewrite EFk in A6, E1, E2.
  assert (Eu : 4 ^ Z.of_nat (p - 1) = QT.ue X) by (unfold QT.ue; clear - A1 EP; lia).
  rewrite Eu in A3, A6, E1, E2.
  assert (ED : D = QT.De X).
  { unfold D, q. rewrite pow_q2. unfold QT.De, QT.Pe. rewrite EP. reflexivity. }
  assert (EF : FF (2 * p + 4) = QT.Fe X).
  { rewrite FF_P4. unfold QT.Fe, QT.Pe. rewrite EP. reflexivity. }
  rewrite EF in TE.
  assert (Ep : Z.of_nat p = QT.pe a) by (unfold QT.pe; clear - Pa; lia).
  assert (Ez : 15 * zA p (lc l) (lgA l) (lgB l) (lin3e63_step.kOf l) = QT.z15 X Fi a) by (unfold QT.z15, QT.Fke; clear - A6; lia).
  assert (ELm : 3 * LN_ (p - 1) = QT.Lm3 X) by (unfold QT.Lm3; clear - A3; lia).
  set (z := zA p (lc l) (lgA l) (lgB l) (lin3e63_step.kOf l)) in *. set (Lm := LN_ (p - 1)) in *.
  match type of E1 with 15 * ?e = _ => set (ev1 := e) in * end.
  match type of E2 with 15 * ?e = _ => set (ev2 := e) in * end.
  assert (EE1 : 15 * ev1 = QT.EV1f X Fi a) by (unfold QT.EV1f, QT.Fke; clear - E1; lia).
  assert (EE2 : 15 * ev2 = QT.EV2f X Fi a) by (unfold QT.EV2f, QT.Fke; clear - E2; lia).
  set (tA := tAzE l) in *.
  assert (ET : 225 * tA = QT.tA225 X Fi a).
  { unfold QT.tA225. rewrite <- Ez, <- ELm, <- EE2, <- Ep.
    replace (225 * tA) with (15 * (15 * tA)) by ring. rewrite TE. replace (Z.of_nat (2 * p + 4)) with (2 * Z.of_nat p + 4) by (clear; lia). ring. }
  assert (EC : 15 * ClE m0 l = QT.Cl15 X Fi a).
  { unfold ClE, KspE, QT.Cl15. fold a p z Lm ev1. rewrite <- Ez, <- ELm, <- EE1, <- Ep, <- Gb. fold ka. ring. }
  assert (EI : 75 * I = QP.I75 16384 X Fi a false) by (unfold QP.I75, I; clear - EV Eg Eb; lia).
  assert (EL : Lam = tA + 53 + 178 * (4 * a + 1) - (ClE m0 l + g + 4 * I) - 1).
  { unfold Lam, LamE, ZcE, eAz. rewrite EaS, Z2Nat.id by exact Hg0. clear; lia. }
  assert (E225 : 225 * T = QT.T225 X Fi a).
  { unfold T. rewrite EL. exact (QT.T225_lin X Fi a tA (ClE m0 l) g I D (Z.of_nat q) ET EC Eg EI ED Eq). }
  assert (HFi : (4 ^ Z.of_nat (m0 + 7) | Fi)).
  { unfold Fi. assert (H4 : 16 ^ Z.of_nat (lin3e63_step.kOf l - 2) = 4 ^ Z.of_nat (2 * (lin3e63_step.kOf l - 2))).
    { rewrite Nat2Z.inj_mul, Z.pow_mul_r by (clear; lia). reflexivity. }
    rewrite H4. apply QT.pdiv.
    pose proof (pow4_lin (S m0)) as PL. clear - PL EA4 Kp Pa. lia. }
  assert (ETL : TL q true Lam = T).
  { unfold TL. rewrite Kc_hb, lin3e69_lci.cO0_k. unfold lin3e69_lci.k1.
    assert (Eqn : q = (2 * P0K ka + 5)%nat) by (unfold ka; rewrite EP0; unfold q; clear; lia).
    assert (Ek : lin3e35_kap.kapG 1 q = (N.of_nat q - 1)%N) by (rewrite Eqn; exact (lin3e106_kc.kap1_q ka ltac:(unfold ka; clear - Hm; lia))).
    rewrite Ek.
    unfold T, D. rewrite q4S. assert (Hq1 : (1 <= q)%nat) by (unfold q; clear; lia). clear - Hq1. lia. }
  destruct (QT.T225_rng X Fi a F1 XF Ha XA) as (R0 & R1 & R2 & R3). rewrite <- E225 in R0, R1, R2, R3.
  assert (R2' : 26 * D <= 100 * T) by (clear - R2 ED; lia). assert (R3' : 100 * T <= 31 * D) by (clear - R3 ED; lia).
  pose proof (QT.T225_low (4 ^ Z.of_nat (m0 + 7)) Fi a HFi) as HLow. fold X in HLow. rewrite <- E225 in HLow.
  assert (E47 : 4 ^ Z.of_nat (m0 + 7) = 4 * 4 ^ Z.of_nat (m0 + 6)).
  { replace (Z.of_nat (m0 + 7)) with (Z.succ (Z.of_nat (m0 + 6))) by (clear; lia). rewrite Z.pow_succ_r by (clear; lia). reflexivity. }
  assert (HM4 : T mod 4 = 0).
  { destruct HLow as [c Ec]. rewrite E47 in Ec. set (y := 4 ^ Z.of_nat (m0 + 6)) in Ec. clear - Ec.
    assert (E : T = 4 * (c * y - 56 * T - 42300 * a - 15210)) by lia. rewrite E, Z.mul_comm, Z.mod_mul; lia. }
  assert (ETN : T = 4 * (T / 4)).
  { pose proof (Z.div_mod T 4 ltac:(clear; lia)) as DM. clear - DM HM4. lia. }
  set (Nn := T / 4) in *.
  assert (HNd : (4 ^ Z.of_nat (m0 + 7) | 225 * (4 * Nn) + 169200 * a + 60840)) by (rewrite <- ETN; exact HLow).
  assert (HDig : DigOK q Nn).
  { apply (DigOK_cut q (m0 + 6) Nn).
    - intros j r _ Hj Hr. exact (QT.low_ok m0 a Nn Hm EA4 HNd j r Hj Hr).
    - intros r Hr. rewrite Eq in Hr. exact (QT.high_ok m0 a Nn Hm EA4 HNd r Hr). }
  assert (HLD : LandDig q true Lam).
  { unfold LandDig. rewrite ETL, q4S. fold D. fold Nn. split; [clear - R0 R1 ED; lia|]. split; [exact HM4|exact HDig]. }
  split; [exact E225|]. split; [exact ETL|]. split; [exact R2'|]. split; [exact R3'|]. split; [exact HM4|].
  split; [exact (QT.N15 m0 a Nn Hm EA4 HNd)|]. split; [exact HDig|]. split; [exact HLD|].
  exact (proj1 (LandOK_dig q Lam true ltac:(unfold q; clear; lia) HLD)).
Qed.
End E.
End lin3e122_lev.

Module lin3e122_seq.
Import Znumtheory Zpow_facts lin3e106_link lin3e72_ind lin3e84_seq lin3e72_join lin3e96_ind lin3e101_hand lin3e112_cls lin3e122_dig lin3e122_lev.
Local Open Scope Z_scope.
Theorem eb4_seq m Fb1 : Nat.even m = false ->
  let q := qE m in let D := 4 * 4 ^ Z.of_nat q in let T := LamL m Fb1 - D - 3 * Z.of_nat q - 3 in
  LandOK q (LamL m Fb1) /\ LandDig q true (LamL m Fb1) /\ TL q true (LamL m Fb1) = T /\
  26 * D <= 100 * T /\ 100 * T <= 31 * D /\ T mod 4 = 0 /\
  Z.divide (4 ^ Z.of_nat (S m + 6)) (15 * (T / 4) + 940 * 4 ^ Z.of_nat (S (S m)) + 74) /\ DigOK q (T / 4).
Proof.
  intro Em. destruct (even_S m Em) as [He Hm].
  pose proof (land_even (S m) (seqL m) (FbStop m Fb1) Hm He (memo_seq_closed m) (FbStop_real m Fb1 Em)) as H.
  cbv zeta in H. destruct H as (_ & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  cbv zeta. split; [exact H9|]. split; [exact H8|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|].
  split; [exact H5|]. split; [exact H6|exact H7].
Qed.
Corollary eb4 m Fb1 : Nat.even m = false -> LandOK (qE m) (LamL m Fb1).
Proof. intro Em. exact (proj1 (eb4_seq m Fb1 Em)). Qed.
End lin3e122_seq.
