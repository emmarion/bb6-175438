(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d26_to_e65_const d40_to_r20_jumpc e22_to_e122_dig e22_to_e55_even e25_to_e74_c0 e54_to_e121_law e55_to_e63_step e56_to_e57_ev
 e67_to_e72_word e72_to_e76_stop e77_to_perf_ta e98_to_e130_ind.
From L3 Require lin3e109_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e109_alt.
Import lin3e65_const lin3e35_kap lin3e56_memo lin3e63_step lin3e76_num lin3e36_res lin3e71_step Znumtheory Zpow_facts lin3e51_wakef lin3r20_round
 lin3e98_inst lin3e109_cst lin3e109_num lin3e106_kc.
Local Open Scope Z_scope.
Module Q := lin3e109_poly.
Lemma mod4_gb g b g75 b3 : 75 * g = g75 -> 3 * b = b3 -> g75 mod 4 = 3 -> b3 mod 4 = 0 -> (g - b) mod 4 = 1.
Proof.
  intros Eg Eb M1 M2.
  pose proof (Z.div_mod g75 4 ltac:(lia)) as D1. pose proof (Z.div_mod b3 4 ltac:(lia)) as D2.
  pose proof (Z.div_mod (g - b) 4 ltac:(lia)) as D3. pose proof (Z.mod_pos_bound (g - b) 4 ltac:(lia)) as B3.
  rewrite M1 in D1. rewrite M2 in D2.
  set (u := g75 / 4) in *. set (v := b3 / 4) in *. set (w := (g - b) / 4) in *. set (r := (g - b) mod 4) in *.
  clearbody u v w r. lia.
Qed.
Lemma pow_q (p : nat) : 4 * 4 ^ Z.of_nat (4 * p + 11) =
  16777216 * (4 ^ Z.of_nat p * 4 ^ Z.of_nat p * 4 ^ Z.of_nat p * 4 ^ Z.of_nat p).
Proof.
  replace (Z.of_nat (4 * p + 11)) with (11 + (Z.of_nat p + Z.of_nat p + Z.of_nat p + Z.of_nat p)) by lia.
  rewrite !Z.pow_add_r by lia. change (4 ^ 11) with 4194304. ring.
Qed.
Section O.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Theorem odd_premises Fb0 :
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (kOf l - i0K ka - 1)%nat in
  let V := VO m0 l Fb0 in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in let D := 4 * 4 ^ Z.of_nat q in
  (4 <= nn)%nat /\ b + 12 * Z.of_nat q <= g /\ (g - b) mod 4 = 1 /\ 8 * Z.of_nat q <= I /\ I + 9 <= D /\
  32 * Z.of_nat q + 28 <= h /\ h <= 4 * I + 28 /\
  65 * D <= 100 * I /\ 100 * I <= 67 * D /\ 122 * D <= 1000 * h /\ 1000 * h <= 123 * D /\ 20 * h <= 4 * I.
Proof using Hm Ho HR.
  intros ka p P0 nn V q b g h I D.
  destruct (ro_basic m0 l Hm Ho HR) as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & _).
  pose proof (ro_g m0 l Hm Ho HR) as Eg. pose proof (ro_b m0 l Hm Ho HR) as Eb. pose proof (ro_V m0 l Hm Ho HR Fb0) as EV.
  pose proof (ro_h m0 l Hm Ho HR) as Eh.
  set (a := aL m0) in *. set (Fi := 16 ^ Z.of_nat (kOf l - 3)) in *. set (X := (3 * a + 1) * Fi) in *.
  fold ka nn g in Eg. fold ka P0 b in Eb. fold V in EV. fold ka nn h in Eh.
  assert (Ha : 0 <= a) by lia.
  assert (Eq : Z.of_nat q = Q.qq a) by (unfold q, Q.qq; fold p; (clear - K100 N4 Pa a p;lia)).
  assert (ED : D = 16777216 * (Q.P 65536 X * Q.P 65536 X * Q.P 65536 X * Q.P 65536 X)).
  { unfold D, q. rewrite pow_q. fold p. unfold Q.P. rewrite <- EP. reflexivity. }
  assert (EI : 75 * I = Q.I75 65536 X Fi a true) by (unfold I, Q.I75; (clear - EV Eb Eg Fi K100 N4 V X a b g; lia)).
  pose proof (Q.o_G1 X Fi a F1 XF Ha XA) as G1. pose proof (Q.o_G3 X Fi a F1 XF Ha XA) as G3.
  pose proof (Q.o_G4 X Fi a F1 XF Ha XA) as G4. pose proof (Q.o_G5 X Fi a F1 XF Ha XA) as G5.
  pose proof (Q.o_G6 X Fi a F1 XF Ha XA) as G6. destruct (Q.o_mod X Fi a) as [M1 M2].
  pose proof (Q.o_ratio X Fi a F1 XF Ha XA) as RT. cbv zeta in RT.
  pose proof (mod4_gb g b _ _ Eg Eb M1 M2) as MG.
  rewrite <- ED in RT. rewrite <- Eq in *. rewrite <- EI in *.
  set (DD := Q.P 65536 X * Q.P 65536 X * Q.P 65536 X * Q.P 65536 X) in *.
  set (g75 := Q.g75 65536 X Fi a) in *. set (b3 := Q.b3 65536 X a) in *. set (H0 := Q.H0 65536 X Fi a) in *.
  clearbody DD g75 b3 H0. clear EV Pa EP.
  split; [exact N4|]. split; [(clear - Eb Eg G1 K100 MG N4 b g p q; lia)|]. split; [exact MG|]. repeat split; (first [clear - D Eh G5 Hm I K100 Kp MG N4 RT V b g h ka nn p q; lia | clear - D G5 I K100 MG N4 RT V b g q; lia | clear - D I K100 MG N4 RT V b g q; lia | clear - Eh G5 K100 N4 h q; lia | clear - D Eh I K100 MG N4 RT V b g h q; lia | clear - D Eh I K100 N4 RT h ka nn q; lia | clear - D Eh G5 Hm I K100 Kp MG N4 RT V b g h p q; lia | lia]).
Qed.
End O.
Section E.
Variables (m0 : nat) (l : Lv) (Fb : N).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Hypothesis HF : FbReal m0 l Fb.
Theorem even_premises :
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (kOf l - i0K ka)%nat in
  let V := VE m0 l Fb in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in let D := 4 * 4 ^ Z.of_nat q in
  let need := 4 * I + 28 + 2 * Z.of_nat (S q) + Z.of_N (gB (S q) 0) + Z.of_N (lin3e58_eb.cOvN (S q)) in
  (4 <= nn)%nat /\ b + 12 * Z.of_nat q <= g /\ (g - b) mod 4 = 1 /\ 8 * Z.of_nat q <= I /\ I + 9 <= D /\
  32 * Z.of_nat q + 28 <= h /\ need <= h /\ need = 4 * I + 3 * Z.of_nat q + 35 /\
  37 * D <= 2000 * I /\ 1000 * I <= 29 * D /\ 114 * D <= 1000 * h /\ 1000 * h <= 116 * D /\ 2 * D <= 10000 * (h - 4 * I).
Proof using Hm He HR HF.
  intros ka p P0 nn V q b g h I D need.
  destruct (re_basic m0 l Hm He HR) as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & _).
  pose proof (re_g m0 l Hm He HR) as Eg. pose proof (re_b m0 l Hm He HR) as Eb. pose proof (re_V m0 l Hm He HR Fb HF) as EV.
  pose proof (re_h m0 l Hm He HR) as Eh.
  set (a := aL m0) in *. set (Fi := 16 ^ Z.of_nat (kOf l - 2)) in *. set (X := (3 * a + 1) * Fi) in *.
  fold ka nn g in Eg. fold ka P0 b in Eb. fold V in EV. fold ka nn h in Eh.
  assert (Ha : 0 <= a) by (clear - A5 a;lia).
  assert (Eq : Z.of_nat q = Q.qq a) by (unfold q, Q.qq; fold p; (clear - K100 N4 Pa a p;lia)).
  assert (ED : D = 16777216 * (Q.P 16384 X * Q.P 16384 X * Q.P 16384 X * Q.P 16384 X)).
  { unfold D, q. rewrite pow_q. fold p. unfold Q.P. rewrite <- EP. reflexivity. }
  assert (EI : 75 * I = Q.I75 16384 X Fi a false) by (unfold I, Q.I75; (clear - EV Eb Eg Fi K100 N4 V X a b g;lia)).
  assert (EN : need = 4 * I + 3 * Z.of_nat q + 35).
  { unfold need. assert (Eq2 : q = (2 * P0K ka + 5)%nat) by (unfold q, ka, p; rewrite EP0; lia).
    rewrite Eq2. rewrite (gB_Sq0 ka ltac:(unfold ka; (clear - Hm; lia))), (cOvN_Sq ka ltac:(unfold ka; (clear - Hm;lia))). lia. }
  pose proof (Q.e_G1 X Fi a F1 XF Ha XA) as G1. pose proof (Q.e_G3 X Fi a F1 XF Ha XA) as G3.
  pose proof (Q.e_G4 X Fi a F1 XF Ha XA) as G4. pose proof (Q.e_G5 X Fi a F1 XF Ha XA) as G5.
  pose proof (Q.e_G6 X Fi a F1 XF Ha XA) as G6. destruct (Q.e_mod X Fi a) as [M1 M2].
  pose proof (Q.e_ratio X Fi a F1 XF Ha XA) as RT. cbv zeta in RT.
  pose proof (mod4_gb g b _ _ Eg Eb M1 M2) as MG.
  rewrite <- ED in RT. rewrite <- Eq in *. rewrite <- EI in *.
  set (DD := Q.P 16384 X * Q.P 16384 X * Q.P 16384 X * Q.P 16384 X) in *.
  set (g75 := Q.g75 16384 X Fi a) in *. set (b3 := Q.b3 16384 X a) in *. set (H0 := Q.H0 16384 X Fi a) in *.
  clearbody DD g75 b3 H0. clear EV Pa EP.
  split; [exact N4|]. split; [(clear - Eb Eg G1 K100 MG N4 b g p q; lia)|]. split; [exact MG|]. rewrite EN. clearbody need. repeat split; (first [clear - D ED Eh G3 G6 Hm I K100 Kp MG N4 RT V b g h ka nn p q; lia | clear - G3 I K100 MG N4 V b g p q; lia | clear - D ED I K100 MG N4 RT V b g q; lia | clear - Eh G3 G6 Hm I K100 Kp MG N4 V b g h p q; lia | clear - Eh G6 I K100 MG N4 V b g h p q; lia | clear - D Eh I K100 N4 RT h ka nn q; lia | clear - D ED Eh I K100 MG N4 RT V b g h ka nn q; lia | lia]).
Qed.
End E.
End lin3e109_alt.

Module lin3e112_eb.
Import Znumtheory Zpow_facts lin3e98_inst lin3e109_num lin3k_phi lin3e16_child lin3e23_seq lin3e65_const lin3e69_lci lin3e35_kap lin3e55_off
 lin3e56_memo lin3e63_step lin3e67_step lin3e72_run lin3e36_res lin3e71_step lin3e51_wakef lin3e106_ev lin3e76_num lin3e70_step lin3e109_alt
 lin3e109_cst.
Local Open Scope Z_scope.
Module QP := lin3e109_poly.
Section PolyE.
Variables X Fi a : Z.
Hypothesis HF : 1 <= Fi.
Hypothesis HX : 64 * Fi <= X.
Hypothesis Ha : 0 <= a.
Hypothesis HA : 3 * a + 1 <= X.
Let Hc : 1 <= 64 := ltac:(lia).
Lemma PP_e : QP.P 16384 X * QP.P 16384 X = 268435456 * X ^ 2.
Proof. unfold QP.P. ring. Qed.
Lemma e_F2 : 75 * (16 * (4096 * (QP.P 16384 X * QP.P 16384 X))) <= QP.g75 16384 X Fi a + 75.
Proof using HF HX Ha HA. rewrite PP_e, QP.g75_e. QP.polyfin 64 X Fi a Hc HF HX Ha HA. Qed.
Lemma e_gub : QP.g75 16384 X Fi a <= 7 * (16777216 * (QP.P 16384 X * QP.P 16384 X * QP.P 16384 X * QP.P 16384 X)).
Proof using HF HX Ha HA. rewrite QP.P4_e, QP.g75_e. QP.polyfin 64 X Fi a Hc HF HX Ha HA. Qed.
Lemma e_G5ub : QP.G5 16384 X Fi a 256 <= 1300 * (268435456 * X ^ 2).
Proof using HF HX Ha HA.
  replace (QP.G5 16384 X Fi a 256) with (322122547200 * X ^ 2 + 233538846720 * (X * Fi) + 122880 * X + 89088 * Fi - 2621440 * X - 2020 * a - 668)
    by (unfold QP.G5, QP.P; ring).
  QP.polyfin 64 X Fi a Hc HF HX Ha HA.
Qed.
Lemma e_X2 : 1 <= X /\ X <= X ^ 2 /\ a <= X /\ X ^ 2 <= X ^ 2 * X ^ 2.
Proof using HF HX Ha HA.
  assert (X1 : 1 <= X) by lia. assert (E2 : X ^ 2 = X * X) by ring. assert (X2 : X <= X ^ 2) by nia.
  split; [exact X1|]. split; [exact X2|]. split; [lia|].
  rewrite <- (Z.mul_1_r (X ^ 2)) at 1. apply Z.mul_le_mono_nonneg_l; lia.
Qed.
End PolyE.
Lemma pow4_lin (n : nat) : 1 + 3 * Z.of_nat n <= 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma hcost_le4 q : (lin3e58_hand.hcost q <= 4)%nat.
Proof. unfold lin3e58_hand.hcost. destruct (snd _); lia. Qed.
Lemma pow_q2 (p : nat) : 4 * 4 ^ Z.of_nat (4 * p + 11) =
  16777216 * (4 ^ Z.of_nat p * 4 ^ Z.of_nat p * 4 ^ Z.of_nat p * 4 ^ Z.of_nat p).
Proof.
  replace (Z.of_nat (4 * p + 11)) with (11 + (Z.of_nat p + Z.of_nat p + Z.of_nat p + Z.of_nat p)) by lia.
  rewrite !Z.pow_add_r by lia. change (4 ^ 11) with 4194304. ring.
Qed.
Lemma FF_P4 (p : nat) : FF (2 * p + 4) = 4096 * (4 ^ Z.of_nat p * 4 ^ Z.of_nat p).
Proof.
  unfold FF. replace (Z.of_nat (2 * p + 4 + 2)) with (6 + (Z.of_nat p + Z.of_nat p)) by lia.
  rewrite !Z.pow_add_r by lia. change (4 ^ 6) with 4096. ring.
Qed.
Section E.
Variables (m0 : nat) (l : Lv) (Fb : N).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Hypothesis HF : FbReal m0 l Fb.
Theorem eb_arith :
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka)%nat in
  let V := VE m0 l Fb in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in let D := 4 * 4 ^ Z.of_nat q in
  let need := 4 * I + 12 * Z.of_nat p + 68 in
  let Lam := LamE m0 l (Z.to_nat g) I in
  need + Z.of_nat (lin3e58_hand.hcost q) <= h /\
  16 * FF (2 * p + 4) <= g + 1 /\
  ClE m0 l + g + h + 4 <= tAzE l + 178 * aL (S m0) + 12 * Z.of_nat p + 120 /\
  7 * D <= 10 * Lam /\ Lam <= 5 * D /\ 0 <= g /\ 0 <= I /\ FF (2 * p + 4) * FF (2 * p + 4) = D.
Proof using Hm He HR HF.
  intros ka p P0 nn V q b g h I D need Lam.
  destruct (even_premises m0 l Fb Hm He HR HF) as (N4 & G1 & G2 & G3 & G4 & G5 & G6 & EN & R1 & R2 & R3 & R4 & R5).
  fold ka p P0 nn V q b g h I D in N4, G1, G2, G3, G4, G5, G6, EN, R1, R2, R3, R4, R5.
  destruct (re_basic m0 l Hm He HR) as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & _ & FT & K100 & EP0 & _).
  pose proof (re_g m0 l Hm He HR) as Eg. fold ka nn g in Eg.
  destruct (re_GK m0 l Hm He HR) as [_ Gb]. fold ka in Gb.
  pose proof HR as (_ & HN & HL & _).
  pose proof (lin3e72_run.tA_lbE m0 l Hm He HN HL) as TL.
  pose proof (lin3e106_ev.tA_even m0 l Hm He HR Fb HF) as TE.
  destruct (lin3e76_num.atoms m0 l Hm He HN HL) as (A1 & _ & A3 & _).
  destruct (lin3e76_num.factsR m0 l Hm He HN HL) as (_ & A21 & _ & HL1 & Z0 & Z1 & _ & V1 & V2).
  destruct (lin3e76_num.EV_bds m0 l Hm He HN HL) as (_ & E1u & _ & E2u).
  pose proof (ClE_pos m0 l Hm He HR Fb HF) as CP.
  set (a := aL m0) in *. set (Fi := 16 ^ Z.of_nat (lin3e63_step.kOf l - 2)) in *. set (X := (3 * a + 1) * Fi) in *.
  assert (Ha : 0 <= a) by (clear - A5 a; lia).
  pose proof (e_F2 X Fi a F1 XF Ha XA) as PF2. pose proof (e_gub X Fi a F1 XF Ha XA) as PGU.
  pose proof (e_G5ub X Fi a F1 XF Ha XA) as PG5. destruct (e_X2 X Fi a F1 XF Ha XA) as (X1 & X2 & AX & X4).
  assert (ED : D = 16777216 * (QP.P 16384 X * QP.P 16384 X * QP.P 16384 X * QP.P 16384 X)).
  { unfold D, q. rewrite pow_q2. fold p. unfold QP.P. rewrite <- EP. reflexivity. }
  assert (EF : FF (2 * p + 4) = 4096 * (QP.P 16384 X * QP.P 16384 X)).
  { rewrite FF_P4. unfold QP.P. rewrite <- EP. reflexivity. }
  assert (EFF : FF (2 * p + 4) * FF (2 * p + 4) = D) by (rewrite ED, EF; ring).
  fold p in TL, TE. rewrite EFF in TL.
  assert (Eq : Z.of_nat q = 184 * a + 59) by (unfold q; fold p; (clear - I1 I2 K100 N4 Pa X X1 a ka nn p; lia)).
  assert (EaS : aL (S m0) = 4 * a + 1) by (unfold a, aL; cbn [Lp]; (clear; lia)).
  assert (Q1 : need + Z.of_nat (lin3e58_hand.hcost q) <= h).
  { pose proof (hcost_le4 q) as HC. pose proof (pow4_lin (q - 10)) as PL.
    assert (E4 : 4 ^ Z.of_nat q = 1048576 * 4 ^ Z.of_nat (q - 10)).
    { replace (Z.of_nat q) with (10 + Z.of_nat (q - 10)) by (clear - A21 F1 Fi I1 I2 K100 N4 Pa X X1 a ka nn p q; lia). rewrite Z.pow_add_r by (first [clear - A21 F1 Fi I1 I2 K100 N4 Pa X X1 a ka nn p q; (first [clear - A21 F1 Fi K100 Pa a p q; lia | clear; lia | lia]) | clear; lia | lia]). reflexivity. }
    unfold need. unfold D in R5. rewrite E4 in R5. set (w := 4 ^ Z.of_nat (q - 10)) in *. clearbody w. (clear - A21 D E4 EF EFF F1 Fi G2 HC I I1 I2 K100 N4 PL Pa R3 R4 R5 TE V X X1 a b g h ka nn p q; (clear - A21 D E4 EF EFF F1 Fi G2 HC I I1 I2 K100 N4 PL Pa R3 R4 R5 TE V X a b g h ka nn p q; lia)). }
  assert (Q2 : 16 * FF (2 * p + 4) <= g + 1) by (rewrite EF; (clear - A21 EF Eg F1 Fi G1 G2 I1 I2 K100 N4 P0 PF2 Pa X X1 a b g ka nn p q; lia)).
  rewrite PP_e in EF. rewrite QP.P4_e in ED.
  assert (EX4 : X ^ 4 = X ^ 2 * X ^ 2) by ring. rewrite EX4 in ED.
  set (XX := X ^ 2) in *. set (XQ := XX * XX) in *.
  rewrite EP in A1.
  assert (CU : 15 * ClE m0 l <= 15000 * (268435456 * XX)).
  { unfold ClE, KspE. fold a. fold ka. unfold p in *.
    set (u := 4 ^ Z.of_nat (lp l - 1)) in *.
    assert (Euu : u * u = 16777216 * XX) by (unfold XX; replace u with (4096 * X) by (clear - A1 K100 X X1 u; lia); ring).
    rewrite Euu in E1u.
    match goal with |- context [EvEF ?x1 ?x2 ?x3] => set (ev1 := EvEF x1 x2 x3) in * end. set (z := zA _ _ _ _ _) in *. set (Lm := LN_ _) in *.
    set (gk := Z.of_N (GK ka (lin3e63_step.kOf l))) in *. clearbody ev1 z Lm gk u. (clear - A1 A21 A3 AX E1u E2u EF Euu F1 Fi Gb Ha I1 I2 K100 N4 PG5 Pa V1 V2 X X1 XA XX Z0 Z1 a ka nn; (clear - A1 A21 A3 E1u E2u F1 Fi Gb I1 I2 K100 N4 PG5 Pa V2 X X1 XA XX Z1 a ka nn; lia)). }
  assert (TU : tAzE l <= 4 * D).
  { unfold p in *. set (F := FF (2 * lp l + 4)) in *.
    assert (HFa : F * (288 * a + 98) <= F * F).
    { apply Z.mul_le_mono_nonneg_l; [rewrite EF; (clear - A21 EF F F1 Fi Ha I1 I2 K100 N4 Pa X X1 XX a ka nn; lia)|]. rewrite EF. (clear - A1 A21 A3 E1u EF F F1 Fi Ha I1 I2 K100 N4 Pa V1 X X1 XA XX a ka nn; (clear - A1 A3 E1u F1 Fi I1 I2 K100 N4 Pa V1 X X1 XA XX a ka nn; lia)). }
    replace (30 * F * (80 * a + 28 - 8 * Z.of_nat (lp l) - 30)) with (- 30 * (F * (288 * a + 98))) in TE by (rewrite Pa; ring).
    assert (HpF : 0 <= 120 * (Z.of_nat (2 * lp l + 4) + 3) * (F + 1)).
    { apply Z.mul_nonneg_nonneg; [(clear - A21 F1 Fi I1 I2 K100 N4 Pa X X1 a ka nn; lia)|rewrite EF; (clear - A21 CP CU EF F F1 Fi I1 I2 K100 N4 Pa X X1 XX a ka nn p; lia)]. }
    set (u := 4 ^ Z.of_nat (lp l - 1)) in *.
    assert (Euu : u * u = 16777216 * XX) by (unfold XX; replace u with (4096 * X) by (clear - A1 K100 X X1 u; lia); ring).
    rewrite Euu in E2u. rewrite Z.pow_2_r, EFF in TE. rewrite EFF in HFa.
    match type of TE with context [EvEF ?x1 ?x2 ?x3] => set (ev2 := EvEF x1 x2 x3) in * end. set (z := zA _ _ _ _ _) in *. set (Lm := LN_ _) in *.
    set (y := F * (288 * a + 98)) in *. set (w := 120 * (Z.of_nat (2 * lp l + 4) + 3) * (F + 1)) in *.
    clearbody ev2 z Lm y w u. rewrite ED in *. (clear - A1 A3 E2u EF EN F Fi HFa HpF I I1 I2 K100 N4 Pa R3 R4 TE X X1 X2 X4 XQ XX Z1 a h ka nn q; lia). }
  assert (Hg0 : 0 <= g) by (clear - A21 F1 Fi G1 G2 I1 I2 K100 N4 P0 Pa X X1 a b g ka nn p q; lia). assert (HI0 : 0 <= I) by (clear - D EF EFF Fi I I1 I2 K100 N4 Pa R1 R3 R4 TE TL TU X X1 XX a h ka nn p; (clear - D EF EFF Fi I I1 I2 K100 N4 P0 Pa R1 R3 R4 TE TL TU V X X1 XX a b g h ka nn p; lia)).
  assert (EL : Lam = tAzE l + 53 + 178 * (4 * a + 1) - (ClE m0 l + g + 4 * I) - 1).
  { unfold Lam, LamE, ZcE, eAz. rewrite EaS, Z2Nat.id by (clear - Hg0 g; lia). (clear - I a g; lia). }
  split; [exact Q1|]. split; [exact Q2|]. rewrite EaS, EL. rewrite QP.P4_e, EX4 in PGU.
  rewrite ED in *. set (cl := ClE m0 l) in *. set (tA := tAzE l) in *. set (g75 := QP.g75 16384 X Fi a) in *.
  clearbody cl tA g75 XQ. clear TE.
  split; [(clear - CU EF EL EN EX4 Eg Fi G2 I I1 I2 K100 Lam N4 P0 PGU Pa Q2 R3 R4 TL V X X1 XX a b g h ka nn p q; (clear - CU EF EN EX4 Eg I K100 PGU Pa Q2 R3 R4 TL X X1 XX a g h ka nn p q; lia))|]. split; [(clear - CU EF EL EN EX4 Eg Eq Fi G2 I I1 I2 K100 Lam N4 PGU Q2 R3 R4 R5 TL V X X1 XX a b g h ka nn p q; (clear - CU EF EX4 Eg Eq I K100 PGU Q2 R3 R4 R5 TL X X1 XX a g h ka nn p q; lia))|]. split; [(clear - CP EX4 Eq Fi G2 G5 Hg0 I I1 I2 K100 N4 R1 R3 R4 TU V X X1 a b g h ka nn q; (clear - CP EX4 Eq Fi G5 Hg0 I K100 R1 R3 R4 TU X X1 a g h ka nn q; lia))|]. split; [(clear - Hg0 g; lia)|]. split; [(clear - HI0 I; lia)|exact EFF].
Qed.
End E.
End lin3e112_eb.
