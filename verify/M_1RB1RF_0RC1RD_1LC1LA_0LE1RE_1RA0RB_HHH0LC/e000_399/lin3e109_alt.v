From L3 Require lin3e109_poly lin3e58_eb.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e65_const lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e76_num lin3e36_res lin3e71_step.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e51_wakef lin3r20_round lin3e98_inst lin3e109_cst lin3e109_num lin3e106_kc.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Module Q := lin3e109_poly.
Local Open Scope Z_scope.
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
  assert (Eq : Z.of_nat q = Q.qq a) by (unfold q, Q.qq; fold p; lia).
  assert (ED : D = 16777216 * (Q.P 65536 X * Q.P 65536 X * Q.P 65536 X * Q.P 65536 X)).
  { unfold D, q. rewrite pow_q. fold p. unfold Q.P. rewrite <- EP. reflexivity. }
  assert (EI : 75 * I = Q.I75 65536 X Fi a true) by (unfold I, Q.I75; lia).
  pose proof (Q.o_G1 X Fi a F1 XF Ha XA) as G1. pose proof (Q.o_G3 X Fi a F1 XF Ha XA) as G3.
  pose proof (Q.o_G4 X Fi a F1 XF Ha XA) as G4. pose proof (Q.o_G5 X Fi a F1 XF Ha XA) as G5.
  pose proof (Q.o_G6 X Fi a F1 XF Ha XA) as G6. destruct (Q.o_mod X Fi a) as [M1 M2].
  pose proof (Q.o_ratio X Fi a F1 XF Ha XA) as RT. cbv zeta in RT.
  pose proof (mod4_gb g b _ _ Eg Eb M1 M2) as MG.
  rewrite <- ED in RT. rewrite <- Eq in *. rewrite <- EI in *.
  set (DD := Q.P 65536 X * Q.P 65536 X * Q.P 65536 X * Q.P 65536 X) in *.
  set (g75 := Q.g75 65536 X Fi a) in *. set (b3 := Q.b3 65536 X a) in *. set (H0 := Q.H0 65536 X Fi a) in *.
  clearbody DD g75 b3 H0. clear EV Pa EP.
  split; [exact N4|]. split; [lia|]. split; [exact MG|]. repeat split; lia.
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
  assert (Ha : 0 <= a) by lia.
  assert (Eq : Z.of_nat q = Q.qq a) by (unfold q, Q.qq; fold p; lia).
  assert (ED : D = 16777216 * (Q.P 16384 X * Q.P 16384 X * Q.P 16384 X * Q.P 16384 X)).
  { unfold D, q. rewrite pow_q. fold p. unfold Q.P. rewrite <- EP. reflexivity. }
  assert (EI : 75 * I = Q.I75 16384 X Fi a false) by (unfold I, Q.I75; lia).
  assert (EN : need = 4 * I + 3 * Z.of_nat q + 35).
  { unfold need. assert (Eq2 : q = (2 * P0K ka + 5)%nat) by (unfold q, ka, p; rewrite EP0; lia).
    rewrite Eq2. rewrite (gB_Sq0 ka ltac:(unfold ka; lia)), (cOvN_Sq ka ltac:(unfold ka; lia)). lia. }
  pose proof (Q.e_G1 X Fi a F1 XF Ha XA) as G1. pose proof (Q.e_G3 X Fi a F1 XF Ha XA) as G3.
  pose proof (Q.e_G4 X Fi a F1 XF Ha XA) as G4. pose proof (Q.e_G5 X Fi a F1 XF Ha XA) as G5.
  pose proof (Q.e_G6 X Fi a F1 XF Ha XA) as G6. destruct (Q.e_mod X Fi a) as [M1 M2].
  pose proof (Q.e_ratio X Fi a F1 XF Ha XA) as RT. cbv zeta in RT.
  pose proof (mod4_gb g b _ _ Eg Eb M1 M2) as MG.
  rewrite <- ED in RT. rewrite <- Eq in *. rewrite <- EI in *.
  set (DD := Q.P 16384 X * Q.P 16384 X * Q.P 16384 X * Q.P 16384 X) in *.
  set (g75 := Q.g75 16384 X Fi a) in *. set (b3 := Q.b3 16384 X a) in *. set (H0 := Q.H0 16384 X Fi a) in *.
  clearbody DD g75 b3 H0. clear EV Pa EP.
  split; [exact N4|]. split; [lia|]. split; [exact MG|]. rewrite EN. clearbody need. repeat split; lia.
Qed.
End E.
