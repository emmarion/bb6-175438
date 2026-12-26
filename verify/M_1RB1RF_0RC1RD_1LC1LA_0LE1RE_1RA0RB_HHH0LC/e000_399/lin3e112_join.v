From BusyCoq Require BB62 Helper.
From L3 Require lin3e58_hand.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e94_trunc lin3e98_inst lin3e106_link.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d18_frame lin3e16_child lin3e25_body lin3e65_const lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e72_ind lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res lin3e21_res lin3e51_wakef lin3e9_inv lin3e17_any lin3e106_ev lin3e84_seq lin3e91_sweep lin3e72_join lin3e70_step lin3e96_ind lin3e101_hand lin3e106_ea lin3e109_alt lin3e109_gh lin3e109_cst lin3e93_sweep lin3e82_word lin3e15_psi lin3e50_sweep lin3b1_jump lin3s7_blk lin3e112_cls.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma endE1 Z P l n r : okG Z -> length Z = P ->
  cfgK K1 [] Z l n r = rden (FE P t1, idx Z, N.of_nat n) l r.
Proof.
  intros HZ HL. destruct (okG_blk Z HZ) as (_ & Hlt & HB). rewrite HL in Hlt, HB.
  unfold cfgK, rden. cbn [isV rin tin kT phiFN]. unfold phiEN. rewrite Nat2N.id, blkFast_eq, HB. reflexivity.
Qed.
Theorem EA_join m Fb0 n Gx objs R cf : Nat.even m = true ->
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let na := nk P0 (dK ka) (G0K ka) nn in let Wa := Wk P0 (dK ka) (G0K ka) nn in
  let V := VO m0 l Fb0 in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  (1 <= n)%nat ->
  TrS ka nn n Gx objs R (resN (LOd m0 l Fb0) [(na, Wa)]) cf ->
  exists X n1, okG X /\ length X = S q /\ Ew X = 4 * I + 28 - h + h mod 4 /\ progress tm cf (rden (FE (S q) t1, idx X, n1) (Lpin m) ([S0]^^(Z.to_nat (h mod 4)) *> rrOf ka nn n Gx objs R)).
Proof.
  intros Em m0 l ka p P0 nn na Wa V q b g h I Hn1 HI.
  assert (Ho : Nat.odd m0 = true) by (unfold m0; rewrite Nat.odd_succ; exact Em).
  assert (Hm : (1 <= m0)%nat) by (unfold m0; lia).
  pose proof (memo_seq_closed m) as HR. fold l m0 in HR.
  destruct (odd_premises m0 l Hm Ho HR Fb0) as (N4 & G1 & G2 & G3 & G4 & G5 & G6 & _).
  fold ka p P0 nn V q b g h I in N4, G1, G2, G3, G4, G5, G6.
  pose proof HR as (_ & HN & HL & _). destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _).
  assert (Hk : (3 <= ka)%nat) by (unfold ka; lia).
  assert (Hb0 : 0 <= b) by (unfold b; lia).
  destruct (trs_shape ka nn Hk FT n Gx objs R _ cf N4 Hn1 ltac:(fold g; lia) ltac:(fold h; lia) HI) as (Ktop & r0 & -> & HK & HZ).
  set (rr := rrOf ka nn n Gx objs R) in *. fold g h P0 in HZ.
  pose proof (ea_odd_exact m0 l Fb0 Ktop [Tp] r0 (Z.to_nat g) (Z.to_nat h) rr Hm Ho HR) as EC. cbv zeta in EC.
  fold ka P0 nn na Wa p q in EC. fold (VO m0 l Fb0) in EC. fold V in EC.
  assert (Eb : Z.of_nat (N.to_nat (bneed P0)) = b) by (unfold b; lia).
  assert (Egb : Z.of_nat (Z.to_nat g - N.to_nat (bneed P0)) = g - b) by lia.
  rewrite Egb in EC. rewrite !Z2Nat.id in EC by lia.
  specialize (EC HK eq_refl HZ ltac:(lia)).
  assert (M4 : ((Z.to_nat g - N.to_nat (bneed P0)) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  specialize (EC M4 G3 G4 ltac:(lia) G6).
  destruct EC as (X & n1 & A0 & A1 & A2 & A3 & _ & A4). exists X, n1. split; [exact A0|]. split; [exact A1|].
  assert (Em4 : Z.of_nat (Z.to_nat h mod 4) = h mod 4) by (rewrite Nat2Z.inj_mod, Z2Nat.id by lia; reflexivity).
  rewrite Em4 in A3. split; [exact A3|].
  replace (Z.to_nat (h mod 4)) with (Z.to_nat h mod 4)%nat by lia.
  unfold Lpin. rewrite <- (leftO m Em). exact A4.
Qed.
Lemma Fin_trailR Gs : forall v, Fin v -> Fin (trailR Gs v).
Proof. induction Gs as [|G Gs IH]; intros v Hv; [exact Hv|]. cbn [trailR]. apply Fin_app, Fin_pow, IH, Hv. Qed.
Theorem EB_join_raw m Fb1 n Gx objs R cf : Nat.even m = false ->
  let m0 := S m in let l := seqL m in let Fb := FbStop m Fb1 in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka)%nat in
  let na := nk P0 (dK ka) (G0K ka) nn in let Wa := Wk P0 (dK ka) (G0K ka) nn in
  let V := VE m0 l Fb in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  let need := 4 * I + 12 * Z.of_nat p + 68 in
  (1 <= n)%nat ->
  TrS ka nn n Gx objs R (resN (LE l Fb) [(na, Wa)]) cf ->
  need + Z.of_nat (lin3e58_hand.hcost q) <= h ->
  16 * FF (2 * p + 4) <= g + 1 ->
  ClE (S m) l + g + h + 4 <= tAzE l + 178 * aL (S (S m)) + 12 * Z.of_nat p + 120 ->
  LandOK q (LamE (S m) l (Z.to_nat g) I) ->
  exists s' np, (1 <= s' <= 2 * Lp q)%nat /\ UO q t1 s' = LamE (S m) l (Z.to_nat g) I /\
    Z.of_nat np = tAzE l - 3 * Z.of_nat s' /\ Forall (le 2%nat) (Kpar q s') /\ NF (blkS q s') /\
    progress tm cf (rden (FO (q - 1) t1, 2 * LpN (q - 1) - 3, 2)%N (ls (Lpin m) (Kpar q s' ++ [O; np]))
      ([S0]^^(Z.to_nat (h - need) - lin3e58_hand.hcost q) *> rrOf ka nn n Gx objs R)).
Proof.
  intros Em m0 l Fb ka p P0 nn na Wa V q b g h I need Hn1 HI Q1 Q2 Q3 Q4.
  destruct (even_S m Em) as [He Hm]. fold m0 in He, Hm.
  pose proof (memo_seq_closed m) as HR. fold l m0 in HR.
  pose proof (FbStop_real m Fb1 Em) as HF. fold l Fb m0 in HF.
  destruct (even_premises m0 l Fb Hm He HR HF) as (N4 & G1 & G2 & G3 & G4 & G5 & G6 & _).
  fold ka p P0 nn V q b g h I in N4, G1, G2, G3, G4, G5, G6.
  pose proof HR as (_ & HN & HL & _). destruct (fits_even m0 l Hm He HN HL) as (FT & _).
  assert (Hk : (3 <= ka)%nat) by (unfold ka; lia).
  assert (Hb0 : 0 <= b) by (unfold b; lia).
  destruct (trs_shape ka nn Hk FT n Gx objs R _ cf N4 Hn1 ltac:(fold g; lia) ltac:(fold h; lia) HI) as (Ktop & r0 & -> & HK & HZ).
  set (rr := rrOf ka nn n Gx objs R) in *. fold g h P0 in HZ.
  assert (HFin : Fin rr).
  { unfold rr, rrOf. apply Fin_trailR. apply (Fin_app ([S1]^^6)), Fin_pow, Fin_den. }
  pose proof (even_end_to_sweep m Fb1 Ktop [Tp] r0 (Z.to_nat g) (Z.to_nat h) rr Em HFin) as EC. cbv zeta in EC.
  fold l m0 Fb in EC. fold ka P0 nn na Wa p q in EC. fold (VE m0 l Fb) in EC. fold V in EC.
  assert (Eb : Z.of_nat (N.to_nat (bneed P0)) = b) by (unfold b; lia).
  assert (Egb : Z.of_nat (Z.to_nat g - N.to_nat (bneed P0)) = g - b) by lia.
  rewrite Egb in EC. rewrite !Z2Nat.id in EC by lia. fold I need in EC.
  specialize (EC HK eq_refl HZ ltac:(lia)).
  assert (M4 : ((Z.to_nat g - N.to_nat (bneed P0)) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  specialize (EC M4 G3 G4 ltac:(lia) Q1 Q2 Q3 Q4).
  destruct EC as (_ & _ & s' & np & B1 & B2 & B3 & B4 & B5 & B6).
  exists s', np. split; [exact B1|]. split; [exact B2|]. split; [exact B5|].
  destruct (parent_law q s' ltac:(unfold q; lia) ltac:(lia) B4) as (HKp & _).
  split; [exact HKp|]. split; [exact B4|exact B6].
Qed.
Lemma endO0 W P l n r : length W = P -> (5 <= LpN P)%N -> W = blkN P (LpN P - 4) ->
  cfgK K1 [0%nat] W l n r = rden (FO P t1, 2 * LpN P - 3, N.of_nat n)%N l r.
Proof.
  intros HL H5 ->. unfold cfgK, rden. cbn [isV rin tin kT phiFN]. unfold phiON.
  replace (2 * LpN P - 3 =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
  replace (2 * LpN P - 3 <=? LpN P)%N with false by (symmetry; apply N.leb_gt; lia).
  rewrite Nat2N.id, blkFast_eq. replace (2 * LpN P - 3 - LpN P - 1)%N with (LpN P - 4)%N by lia. reflexivity.
Qed.
Notation GE m Fb1 :=
  (Z.to_nat (hE m - (4 * IE m Fb1 + 12 * Z.of_nat (lp (seqL m)) + 68)) - lin3e58_hand.hcost (qE m))%nat.
Notation WcE m := (blkN (qE m - 1) (LpN (qE m - 1) - 4)).
Notation scE m Fb1 := ((K1, [0%nat], (qE m - 1)%nat, Ew (WcE m) - Z.of_nat (GE m Fb1)) : sst).
Notation aEBN m Fb1 := (Z.to_N (aEB m Fb1)).
Theorem EB_join m Fb1 n Gx objs R cf : Nat.even m = false ->
  let l := seqL m in let q := qE m in let ka := (S m + 2)%nat in let P0 := P0K ka in
  let na := nk P0 (dK ka) (G0K ka) (nnE m) in let Wa := Wk P0 (dK ka) (G0K ka) (nnE m) in
  (1 <= n)%nat ->
  TrS ka (nnE m) n Gx objs R (resN (LE l (FbStop m Fb1)) [(na, Wa)]) cf ->
  LandOK q (LamL m Fb1) ->
  exists s' np, (1 <= s' <= 2 * Lp q)%nat /\ UO q t1 s' = LamL m Fb1 /\ NF (blkS q s') /\
    Z.of_nat np = tAzE l - 3 * Z.of_nat s' /\
    progress tm cf (rden (FO (q - 1) t1, 2 * LpN (q - 1) - 3, 2)%N (ls (Lpin m) (Kpar q s' ++ [O; np]))
      ([S0]^^(GE m Fb1) *> rrOf ka (nnE m) n Gx objs R)).
Proof.
  intros Em l q ka P0 na Wa Hn1 HI Q4.
  destruct (eb_seq m Fb1 Em) as (Q1 & Q2 & Q3 & _).
  cbv zeta in Q1, Q2, Q3.
  destruct (EB_join_raw m Fb1 n Gx objs R cf Em Hn1 HI Q1 Q2 Q3 Q4) as (s' & np & B1 & B2 & B5 & _ & B4 & RR).
  exists s', np. split; [exact B1|]. split; [exact B2|]. split; [exact B4|]. split; [exact B5|exact RR].
Qed.
