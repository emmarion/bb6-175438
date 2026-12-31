(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d27_to_d36_late e17_to_e54_endl e25_to_e67_next e56_to_e71_step e63_to_e72_lev e77_to_e98_inst e98_to_e106_ev.
From L3 Require lin3e109_num c4_to_e30_gen.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e109_alt.
Import lin3e65_const lin3e35_kap lin3e56_memo lin3e67_step lin3e51_wakef lin3e98_inst lin3e109_cst lin3e109_num.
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
(* WHERE THE WOKEN REGISTER STANDS. In the unit D = 4 ^ (q+1) the gaps and the register have the same coarse sizes at both
   parities. Its value 4 I + 28 - h behind the last gap h decides what follows: at an odd level it lies between 19/8 D and
   3 D, and the level folds; at an even one it is negative, by at least D / 8192 and at most D / 20, and there is a child. *)
Theorem level_ratio m0 l : (1 <= m0)%nat -> Level m0 l ->
  let ka := (m0 + 2)%nat in let q := (4 * lp l + 11)%nat in let b := Z.of_N (bneed (P0K ka)) in
  let g := gOf ka in let h := hOf ka in let I := stopV m0 l - (g - b) in let D := 4 * 4 ^ Z.of_nat q in
  let s := 4 * I + 28 - h in
  1000000 * (Z.of_nat q + 1) <= D /\ b + 12 * Z.of_nat q <= g <= D /\ (g - b) mod 4 = 1 /\
  D <= 100 * I <= 67 * D /\ D <= 10 * h <= 10 * D /\
  if Nat.even m0 then D <= - 8192 * s /\ - 20 * s <= D else 19 * D <= 8 * s <= 24 * D.
Proof.
  intros Hm HL ka q b g h I D s.
  destruct (level_size m0 l Hm HL) as (Pa & A5 & EP & F1 & XF & XA & _). destruct (prices m0 l Hm HL) as (_ & Eg & Eb & EV & Eh).
  fold ka b g h in Eg, Eb, Eh. set (V := stopV m0 l) in *. set (a := aL m0) in *. set (Fi := lastPow m0) in *. set (X := headX m0) in *.
  assert (Ha : 0 <= a) by (clear - A5; destruct (Nat.even m0); lia).
  assert (Eq : Z.of_nat q = Q.qq a) by (unfold q, Q.qq; clear - Pa; lia).
  assert (ED : forall C, 4 ^ Z.of_nat (lp l) = C * X -> D = 16777216 * (Q.P C X * Q.P C X * Q.P C X * Q.P C X)).
  { intros C E. unfold D, q. rewrite pow_q, E. reflexivity. }
  apply ED in EP. unfold Nat.odd in EV. set (e := Nat.even m0) in *.
  pose proof (Q.ratio X Fi a (negb e) F1 ltac:(destruct e; exact XF) Ha XA) as R. cbv zeta in R.
  pose proof (gap_residue _ _ _ _ _ _ Eg Eb) as M.
  assert (EI : 75 * I = 5 * Q.V15 (if e then 16384 else 65536) X Fi a (negb e) - 75 * g + 25 * (3 * b)) by (unfold I; clear - EV; lia).
  rewrite Eg, Eb in EI.
  assert (ES : 4800 * s = 256 * (75 * I) + 134400 - 15 * (320 * h)) by (unfold s; lia). rewrite EI, Eh in ES.
  destruct e; cbn [negb] in *; unfold Q.S4800 in R; cbv zeta iota in R; unfold Q.I75 in R;
    rewrite <- ES, <- EI, <- Eg, <- Eb, <- Eq, <- EP, <- Eh in R; clearbody s I D; clear - R M; lia.
Qed.
End lin3e109_alt.

Module lin3e112_eb.
Import lin3e98_inst lin3e109_num lin3e16_child lin3e65_const lin3e35_kap lin3e56_memo lin3e67_step lin3e51_wakef lin3e106_ev lin3e109_alt
 lin3e109_cst.
Local Open Scope Z_scope.
Lemma pow4_lin (n : nat) : 1 + 3 * Z.of_nat n <= 4 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.
Lemma hcost_le4 q : (2 <= q)%nat -> (lin3e58_hand.hcost q <= 4)%nat.
Proof. intro Q. exact (c4_to_e30_gen.lin3c4_gap.roundT_c_le4 _ _ _ _ _ (lin3e58_hand.woken_round q Q)). Qed.
Section E.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HL : Level m0 l.
(* The gap that the frozen register leaves holds the marker of the pinch, and the register that the left end starts there
   has a value T = Lam - D - 3 q - 3 between D / 5 and D. *)
Theorem child_room :
  let ka := (m0 + 2)%nat in let p := lp l in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed (P0K ka)) in
  let g := gOf ka in let I := stopV m0 l - (g - b) in let D := 4 * 4 ^ Z.of_nat q in
  let Lam := LamE m0 l (Z.to_nat g) I in
  16 * FF (2 * p + 4) <= ZcE m0 l (Z.to_nat g) I + 1 /\ Lam mod 4 = 0 /\
  D <= 5 * (Lam - D - 3 * Z.of_nat q - 3) /\ Lam < 2 * D + 3 * Z.of_nat q + 3.
Proof using Hm He HL.
  intros ka p q b g I D Lam. assert (Hm1 : (1 <= m0)%nat) by lia.
  destruct (level_size m0 l Hm1 HL) as (Pa & A5 & EP & F1 & XF & XA & _). destruct (prices m0 l Hm1 HL) as (Gb & Eg & Eb & EV & _).
  pose proof (stop_num m0 l Hm1 HL) as Y. pose proof (net_law m0 l Hm1 HL) as Price. pose proof (ClE_pos m0 l Hm1 HL) as C.
  destruct (level_ratio m0 l Hm1 HL) as (_ & (G0 & _) & _ & (I0 & _) & _).
  unfold Nat.odd in EV, Y. rewrite He in A5, EP, XF, Gb, Eg, Eb, EV, Y. cbn [negb] in EV, Y.
  fold ka p q b g in Pa, EP, Gb, Eg, Eb, Price, G0, I0. fold I D in I0. set (V := stopV m0 l) in *.
  set (a := aL m0) in *. set (Fi := lastPow m0) in *. set (X := headX m0) in *.
  assert (Hg : 0 <= g) by (unfold b in G0; clear - G0; lia).
  assert (EF : FF (2 * p + 4) = Q.Fe X) by (rewrite lin3e69_step.FF_P4; unfold Q.Fe, Q.P; rewrite EP; reflexivity).
  assert (EFF : FF (2 * p + 4) * FF (2 * p + 4) = D) by (unfold D, q; rewrite lin3e69_step.FF_P4, pow_q; ring).
  assert (ED : D = Q.De X) by (rewrite <- EFF, EF; reflexivity).
  assert (EI : 75 * I = Q.I75 16384 X Fi a false) by (unfold I, Q.I75; clear - EV Eb Eg; lia).
  pose proof (Q.child_ratio X Fi a F1 XF ltac:(clear - A5; lia) XA) as RT. pose proof (Q.T225_mod4 X Fi a) as H4.
  assert (E225 : 225 * (Lam - D - 3 * Z.of_nat q - 3) = Q.T225 X Fi a).
  { unfold Q.T225. rewrite <- ED, <- EF, <- Y, <- Gb, <- Eg, <- EI.
    unfold Lam, LamE, eAz, ZcE, ClE. rewrite aL_S, Z2Nat.id by exact Hg.
    fold ka p b g a. unfold q. clear - Pa Price EFF. lia. }
  rewrite <- E225, <- ?Eg, <- ?EF, <- ?ED in RT. rewrite <- E225 in H4.
  assert (Dq : 0 < 4 ^ Z.of_nat q) by (apply Z.pow_pos_nonneg; lia).
  unfold ZcE. rewrite Z2Nat.id by exact Hg. split; [clear - RT C I0 Dq; unfold D in *; lia|].
  split; [unfold D, q in H4; clear - H4; lia|]. clear - RT. lia.
Qed.
End E.
End lin3e112_eb.
