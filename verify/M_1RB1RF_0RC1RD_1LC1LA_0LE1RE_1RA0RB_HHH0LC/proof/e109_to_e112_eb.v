(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d27_to_d36_late e101_to_i18_meter e17_to_e54_endl e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e50_to_e54_e3end e50_to_e87_run
 e56_to_e71_step e61_to_e112_gap e63_to_e72_lev e70_to_e84_gen e72_climb_to_climb e72_to_e76_num e77_to_e98_inst e98_to_e106_ev e9_to_e16_pi.
From L3 Require lin3e109_num lin3e122_poly.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e109_alt.
Import lin3e65_const lin3e35_kap lin3e56_memo lin3e63_step lin3e76_num lin3e36_res lin3e71_step Znumtheory Zpow_facts lin3e51_wakef lin3r20_round
 lin3e98_inst lin3e109_cst lin3e109_num lin3e106_kc.
Local Open Scope Z_scope.
Module Q := lin3e109_poly.
(* The gap has the same residue on both parities. Both coefficients
   75 and 3 are minus one modulo four. *)
Lemma gap_residue C X Fi a g b : 75 * g = Q.g75 C X Fi a -> 3 * b = Q.b3 C X a ->
  (g - b) mod 4 = 1.
Proof.
  intros Eg Eb. destruct (Q.residues C X Fi a) as [M1 M2].
  rewrite <- Eg in M1. rewrite <- Eb in M2. lia.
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
Theorem odd_premises :
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (kOf l - i0K ka - 1)%nat in
  let V := VO m0 l in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in let D := 4 * 4 ^ Z.of_nat q in
  (4 <= nn)%nat /\ b + 12 * Z.of_nat q <= g /\ (g - b) mod 4 = 1 /\ 8 * Z.of_nat q <= I /\ I + 9 <= D /\
  32 * Z.of_nat q + 28 <= h /\ h <= 4 * I + 28 /\
  65 * D <= 100 * I /\ 100 * I <= 67 * D /\ 122 * D <= 1000 * h /\ 1000 * h <= 123 * D /\ 20 * h <= 4 * I.
Proof using Hm Ho HR.
  intros ka p P0 nn V q b g h I D.
  destruct (ro_basic m0 l Hm Ho HR) as (Pa & A5 & Kp & EP & F1 & XF & XA & I1 & I2 & N4 & FT & K100 & EP0 & _).
  destruct (odd_prices m0 l Hm Ho HR) as (Eg & Eb & EV & Eh).
  set (a := aL m0) in *. set (Fi := 16 ^ Z.of_nat (kOf l - 3)) in *. set (X := (3 * a + 1) * Fi) in *.
  fold ka nn g in Eg. fold ka P0 b in Eb. fold V in EV. fold ka nn h in Eh.
  assert (Ha : 0 <= a) by lia.
  assert (Eq : Z.of_nat q = Q.qq a) by (unfold q, Q.qq; fold p; (clear - K100 N4 Pa a p;lia)).
  assert (ED : D = 16777216 * (Q.P 65536 X * Q.P 65536 X * Q.P 65536 X * Q.P 65536 X)).
  { unfold D, q. rewrite pow_q. fold p. unfold Q.P. rewrite <- EP. reflexivity. }
  assert (EI : 75 * I = Q.I75 65536 X Fi a true) by (unfold I, Q.I75; (clear - EV Eb Eg Fi K100 N4 V X a b g; lia)).
  pose proof (Q.o_ratio X Fi a F1 XF Ha XA) as RT. cbv zeta in RT.
  rewrite <- Eg, <- Eb, <- Eq, <- ED, <- EI in RT.
  split; [exact N4|]. split; [clear - RT; lia|]. split; [exact (gap_residue _ _ _ _ _ _ Eg Eb)|].
  clearbody I D h q. clear - RT Eh. lia.
Qed.
End O.
End lin3e109_alt.

Module lin3e112_eb.
Import Znumtheory Zpow_facts lin3e98_inst lin3e109_num lin3k_phi lin3e16_child lin3e23_seq lin3e65_const lin3e69_lci lin3e35_kap lin3e55_off
 lin3e56_memo lin3e63_step lin3e67_step lin3e72_run lin3e36_res lin3e71_step lin3e51_wakef lin3e106_ev lin3e76_num lin3e70_step lin3e109_alt
 lin3e109_cst lin3e122_dig lin3e101_hand.
Local Open Scope Z_scope.
Lemma pow4_lin (n : nat) : 1 + 3 * Z.of_nat n <= 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma hcost_le4 q : (lin3e58_hand.hcost q <= 4)%nat.
Proof. unfold lin3e58_hand.hcost. destruct (snd _); lia. Qed.
Section E.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Theorem even_premises :
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (kOf l - i0K ka)%nat in
  let V := VE m0 l in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in let D := 4 * 4 ^ Z.of_nat q in
  let Lam := LamE m0 l (Z.to_nat g) I in
  4 * I + 12 * Z.of_nat p + 68 + Z.of_nat (lin3e58_hand.hcost q) <= h /\
  16 * FF (2 * p + 4) <= ZcE m0 l (Z.to_nat g) I + 1 /\ Lam mod 4 = 0 /\
  D + 3 * Z.of_nat q + 3 <= Lam /\ Lam < 2 * D + 3 * Z.of_nat q + 3 /\ LandOK q Lam /\
  8 * Z.of_nat q <= I /\ I + 9 <= D /\ (4 <= nn)%nat /\
  b + 12 * Z.of_nat q <= g /\ (g - b) mod 4 = 1 /\ 32 * Z.of_nat q + 28 <= h /\
  37 * D <= 2000 * I /\ 1000 * I <= 29 * D /\ 114 * D <= 1000 * h /\ 1000 * h <= 116 * D /\ 2 * D <= 10000 * (h - 4 * I).
Proof using Hm He HR.
  intros ka p P0 nn V q b g h I D Lam.
  destruct (re_basic m0 l Hm He HR) as (Pa & A5 & Kp & EP & F1 & XF & XA & _ & _ & N4 & _ & _ & EP0 & EA4).
  destruct (even_prices m0 l Hm He HR) as (Gb & Eg & Eb & EV & Eh).
  pose proof (even_read m0 l Hm He HR) as Y. pose proof (net_even m0 l Hm He HR) as Price.
  set (a := aL m0) in *. set (Fi := 16 ^ Z.of_nat (kOf l - 2)) in *. set (X := (3 * a + 1) * Fi) in *.
  fold ka p P0 nn V b g h in Pa, Kp, EP, Gb, Eg, Eb, EV, Eh, Y, Price, N4.
  assert (Eq : Z.of_nat q = Q.qq a) by (unfold q, Q.qq; clear - Pa; lia).
  assert (EF : FF (2 * p + 4) = Q.Fe X).
  { rewrite lin3e69_step.FF_P4. unfold Q.Fe, Q.P. rewrite EP. reflexivity. }
  assert (EFF : FF (2 * p + 4) * FF (2 * p + 4) = D).
  { unfold D, q. rewrite lin3e69_step.FF_P4, pow_q. ring. }
  assert (ED : D = Q.De X) by (rewrite <- EFF, EF; reflexivity).
  assert (EI : 75 * I = Q.I75 16384 X Fi a false) by (unfold I, Q.I75; clear - EV Eb Eg; lia).
  pose proof (Q.e_ratio X Fi a F1 XF ltac:(clear - A5; lia) XA) as RT. cbv zeta in RT.
  rewrite <- Eg, <- Eb, <- Eq, <- ED, <- EI, <- EF in RT.
  assert (Hg : 0 <= g) by (unfold b in RT; clear - RT; lia).
  set (T := Lam - D - 3 * Z.of_nat q - 3).
  assert (E225 : 225 * T = Q.T225 X Fi a).
  { unfold Q.T225. rewrite <- ED, <- EF, <- Y, <- Gb, <- Eg, <- EI.
    unfold T, Lam, LamE, eAz, ZcE, ClE. rewrite aL_S, Z2Nat.id by exact Hg.
    fold ka p V b g a. unfold Q.qq in Eq. clear - Pa Price Eq EFF. lia. }
  rewrite <- E225 in RT.
  assert (HFi : (4 ^ Z.of_nat (m0 + 7) | Fi)).
  { unfold Fi. rewrite lin3e72_climb.p16_4. apply lin3e72_word.p4_dvd.
    pose proof (pow4_lin (S m0)) as PL. clear - PL EA4 Kp Pa. lia. }
  pose proof (lin3e122_poly.T225_low (4 ^ Z.of_nat (m0 + 7)) Fi a ltac:(lia) HFi) as Low.
  fold X in Low. rewrite <- E225 in Low.
  destruct (lin3e122_poly.landing_clear m0 q a T Hm EA4 Eq ltac:(clear - RT; lia) Low) as [H4 W].
  assert (Land : LandOK q Lam).
  { assert (ETL : TL q true Lam = T).
    { unfold TL. rewrite Kc_hb, lin3e69_lci.cO0_k. unfold lin3e69_lci.k1.
      assert (Eqn : q = (2 * P0K ka + 5)%nat) by (unfold ka; rewrite EP0; unfold q; clear; lia).
      rewrite Eqn, (lin3e106_kc.kap1_q ka ltac:(unfold ka; lia)), <- Eqn.
      unfold T, D. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. unfold q. clear; lia. }
    apply (LandOK_clear q Lam true ltac:(unfold q; clear; lia)); rewrite ETL; [|exact H4|exact W].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. fold D. clear - RT. lia. }
  pose proof (gap_residue _ _ _ _ _ _ Eg Eb) as M. pose proof (hcost_le4 q) as HC.
  pose proof (ClE_pos m0 l Hm He HR) as C.
  unfold ZcE. rewrite Z2Nat.id by exact Hg.
  assert (U : Lam mod 4 = 0) by (unfold T, D, q in H4; clear - H4; lia).
  assert (R : Z.of_nat q = 4 * Z.of_nat p + 11) by (unfold q; lia).
  clear - RT Eh Land N4 M HC C U R. unfold T in RT. clearbody Lam I D g h b q.
  repeat apply conj; first [assumption | lia].
Qed.
End E.
End lin3e112_eb.
