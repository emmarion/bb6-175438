(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late e0_to_e0_fastphi e101_to_e106_link
 e109_to_e112_eb e131_to_f79_base e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e201_to_e203_parent e21_to_e196_balance
 e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e37_to_e127_toti e50_to_e54_e3end e56_to_e84_odd e61_to_e112_gap e63_to_e72_lev e70_to_e84_gen
 e74_to_e76_ev e74_to_e91_irr e74_to_e96_ind e77_to_e98_inst e93_to_e191_boundary e94_to_e109_gh e98_to_e106_ev e9_to_e16_pi r_to_t_count.
From L3 Require lin3e200_scale.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e112_cls.
Import List Znumtheory Zpow_facts lin3e17_law lin3e98_inst lin3e109_num lin3e106_link lin3t_round lin3k_phi lin3d14_kappa lin3d16_epk lin3d18_frame
 lin3e16_child lin3e22_chk lin3e65_const lin3e69_lci lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind lin3e74_c0 lin3e74_run lin3e36_res lin3e23_end
 lin3e9_unit lin3e51_wakef lin3e106_ev lin3e84_seq lin3e91_sweep lin3e72_join lin3e70_step lin3e96_ind lin3e101_hand lin3e109_cst lin3e15_psi
 lin3s7_blk lin3e112_gap lin3e112_eb.
Local Open Scope Z_scope.
Notation qE m := (4 * lp (seqL m) + 11)%nat.
Notation nnE m := (lin3e63_step.kOf (seqL m) - i0K (S m + 2))%nat.
Notation gE m := (gOf (S m + 2) (nnE m)).
Notation hE m := (hOf (S m + 2) (nnE m)).
Notation IE m Fb1 := (VE (S m) (seqL m) (FbStop m Fb1) - (gE m - Z.of_N (bneed (P0K (S m + 2)))))%Z.
Notation LamL m Fb1 := (LamE (S m) (seqL m) (Z.to_nat (gE m)) (IE m Fb1)).
Notation aEB m Fb1 :=
  (tAzE (seqL m) + 3 * LamL m Fb1 - 3 * Z.of_nat (lin3d14_kappa.SW (qE m)) - 6 * Z.of_nat (qE m) - 2)%Z.
Notation kEB m Fb1 :=
  (- 4 * LamL m Fb1 + 4 * Z.of_nat (lin3d14_kappa.SW (qE m)) + 12 * Z.of_nat (qE m) + 29)%Z.
Theorem eb_seq m Fb1 : Nat.even m = false ->
  let p := lp (seqL m) in let q := qE m in let D := 4 * 4 ^ Z.of_nat q in
  let need := 4 * IE m Fb1 + 12 * Z.of_nat p + 68 in
  need + Z.of_nat (lin3e58_hand.hcost q) <= hE m /\
  16 * FF (2 * p + 4) <= gE m + 1 /\
  ClE (S m) (seqL m) + gE m + hE m + 4 <= tAzE (seqL m) + 178 * aL (S (S m)) + 12 * Z.of_nat p + 120 /\
  7 * D <= 10 * LamL m Fb1 /\ LamL m Fb1 <= 5 * D /\ 0 <= gE m /\ 0 <= IE m Fb1 /\ FF (2 * p + 4) * FF (2 * p + 4) = D.
Proof.
  intro Em. destruct (even_S m Em) as [He Hm].
  exact (eb_arith (S m) (seqL m) (FbStop m Fb1) Hm He (memo_seq_closed m) (FbStop_real m Fb1 Em)).
Qed.
Theorem eb_gap m Fb1 s' np sp : Nat.even m = false ->
  (1 <= s' <= 2 * Lp (qE m))%nat -> UO (qE m) t1 s' = LamL m Fb1 -> NF (blkS (qE m) s') ->
  Z.of_nat np = tAzE (seqL m) - 3 * Z.of_nat s' ->
  N.of_nat sp = stOf (S (qE m)) (hbS (qE m) s') (idx (blkS (qE m) s' ++ [pD])) ->
  Z.of_N (aE sp np) = aEB m Fb1.
Proof.
  intros Em Hs EU HN Enp Esp.
  pose proof (par_gap (qE m) s' sp ltac:(lia) Hs HN Esp) as G. rewrite EU in G.
  unfold aE. rewrite nat_N_Z. lia.
Qed.
Theorem eb_cells m Fb1 s' sp : Nat.even m = false ->
  (1 <= s' <= 2 * Lp (qE m))%nat -> UO (qE m) t1 s' = LamL m Fb1 -> NF (blkS (qE m) s') ->
  N.of_nat sp = stOf (S (qE m)) (hbS (qE m) s') (idx (blkS (qE m) s' ++ [pD])) ->
  phiO (S (qE m)) sp = (2 :: (hdd (hbS (qE m) s') :: dg (blkS (qE m) s') ++ [0; 1]) ++ [0])%nat ->
  Z.of_nat (lin3e51_blife.clO (S (qE m)) sp) - 3 * Z.of_nat sp = kEB m Fb1.
Proof.
  intros Em Hs EU HN Esp Ephi.
  pose proof (par_cells (qE m) s' sp ltac:(lia) Hs HN Esp Ephi) as G. rewrite EU in G. lia.
Qed.
Lemma SW_le P : (lin3d14_kappa.SW P <= 3 * P)%nat.
Proof. unfold lin3d14_kappa.SW. pose proof (lin3d14_kappa.dsum_dg_le (blk P (Lp P - 1))) as H. rewrite blk_len in H. exact H. Qed.
Lemma qE_pk m : Nat.even m = false -> qE m = (46 * Lp (S (S m)) + 13)%nat.
Proof.
  intro Em. destruct (even_S m Em) as [He Hm].
  destruct (re_basic (S m) (seqL m) Hm He (memo_seq_closed m)) as (Pa & _). unfold aL in Pa. cbn [Lp] in *. lia.
Qed.
Lemma SW_qE m : Nat.even m = false -> lin3d14_kappa.SW (qE m) = (qE m - 1)%nat.
Proof. intro Em. rewrite (qE_pk m Em), (lin3d16_epk.SW_pk (S (S m)) ltac:(lia)). lia. Qed.
Theorem aEB_closed m Fb1 : Nat.even m = false ->
  aEB m Fb1 = tAzE (seqL m) + 3 * LamL m Fb1 - 9 * Z.of_nat (qE m) + 1 /\
  kEB m Fb1 = - 4 * LamL m Fb1 + 16 * Z.of_nat (qE m) + 25.
Proof. intro Em. rewrite (SW_qE m Em). split; lia. Qed.
Theorem eb_class m Fb1 : Nat.even m = false ->
  let p' := lp (seqL (S m)) in
  cFS m + 4 <= aEB m Fb1 /\ aEB m Fb1 < thrS m /\
  (aEB m Fb1 - cFS m - 4) + 4 ^ Z.of_nat (S (qE m)) + 16 ^ Z.of_nat p' <= EvEK p' (lin3e23_end.x0N (S (S m) + 2)).
Proof.
  intros Em p'.
  destruct (eb_seq m Fb1 Em) as (_ & _ & _ & L1 & L2 & _ & _ & _). cbv zeta in L1, L2.
  pose proof (memo_seq_closed (S m)) as HR'.
  destruct (lin3e74_c0.EV0_bd (S (S m)) (seqL (S m)) ltac:(lia) HR' (na_seq (S m))) as [EB _]. fold p' in EB.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  destruct (re_basic (S m) (seqL m) Hm He HR) as (Pa & A21 & _).
  assert (Ep' : p' = (qE m - 1)%nat) by (unfold p'; rewrite lp_S; lia).
  pose proof (lin3e17_law.LpN_Z p') as EL. fold (LN_ p') in EL.
  replace (S p') with (qE m) in EL by lia.
  pose proof (SW_le (qE m)) as HS.
  assert (EaS : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  pose proof (pow4_lin (qE m - 10)) as PL.
  assert (E4 : 4 ^ Z.of_nat (qE m) = 1048576 * 4 ^ Z.of_nat (qE m - 10)).
  { replace (Z.of_nat (qE m)) with (10 + Z.of_nat (qE m - 10)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  assert (ES : 4 ^ Z.of_nat (S (qE m)) = 4 * 4 ^ Z.of_nat (qE m)) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  assert (EQ : 16 * 16 ^ Z.of_nat p' = 4 ^ Z.of_nat (qE m) * 4 ^ Z.of_nat (qE m)).
  { rewrite <- Z.pow_add_r by (clear - A21 Pa;lia). change 16 with (4 ^ 2) at 2. rewrite <- Z.pow_mul_r by (clear - p';lia).
    change 16 with (4 ^ 2). rewrite <- Z.pow_add_r by lia. f_equal. clear - A21 Ep' Pa p';lia. }
  unfold thrS, cFS. rewrite (tAS_oddm m Em). fold p'. rewrite EaS, ES.
  set (w := 4 ^ Z.of_nat (qE m)) in *. set (w0 := 4 ^ Z.of_nat (qE m - 10)) in *.
  assert (W2 : 1048576 * w <= w * w) by (apply Z.mul_le_mono_nonneg_r; (clear - A21 E4 EL PL Pa p' w w0;lia)).
  set (ww := w * w) in *. set (Qq := 16 ^ Z.of_nat p') in *.
  set (ev := EvEK p' (lin3e23_end.x0N (S (S m) + 2))) in *. set (Lam := LamL m Fb1) in *. set (tA := tAzE (seqL m)) in *.
  set (sw := lin3d14_kappa.SW (qE m)) in *. set (a := aL (S m)) in *. set (Ln := LN_ p') in *.
  clearbody ww Qq ev Lam tA sw a Ln w0. lia.
Qed.
End lin3e112_cls.

Module lin3e112_join.
Import List Znumtheory Zpow_facts lin3e94_trunc lin3e98_inst lin3e106_link lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d18_frame lin3e16_child
 lin3e25_body lin3e65_const lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res
 lin3e21_res lin3e51_wakef lin3e9_inv lin3e17_any lin3e106_ev lin3e84_seq lin3e72_join lin3e70_step lin3e96_ind lin3e101_hand lin3e109_alt lin3e109_gh
 lin3e109_cst lin3e93_sweep lin3e82_word lin3e15_psi lin3e50_sweep lin3b1_jump lin3s7_blk lin3e112_cls.
Local Open Scope Z_scope.
Lemma endE1 Z P l n r : okG Z -> length Z = P ->
  cfgK K1 [] Z l n r = rden (FE P t1, idx Z, N.of_nat n) l r.
Proof.
  intros HZ HL. destruct (okG_blk Z HZ) as (_ & Hlt & HB). rewrite HL in Hlt, HB.
  unfold cfgK, rden. cbn [isV rin tin kT phiFN]. unfold phiEN. rewrite Nat2N.id, blkFast_eq, HB. reflexivity.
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
  assert (Hk : (3 <= ka)%nat) by (unfold ka; (clear - Hm m0;lia)).
  destruct (trs_shape ka nn Hk FT n Gx objs R _ cf N4 Hn1 ltac:(fold g; (clear - G1 G2 N4 P0 b g ka l nn p q;lia)) ltac:(fold h; (clear - G5 N4 h ka l nn p q;lia)) HI) as (Ktop & r0 & -> & HK & HZ).
  set (rr := rrOf ka nn n Gx objs R) in *. fold g h P0 in HZ.
  assert (HFin : Fin rr).
  { unfold rr, rrOf. apply Fin_trailR. apply (Fin_app ([S1]^^6)), Fin_pow, Fin_den. }
  pose proof (even_end_to_sweep m Fb1 Ktop [Tp] r0 (Z.to_nat g) (Z.to_nat h) rr Em HFin) as EC. cbv zeta in EC.
  fold l m0 Fb in EC. fold ka P0 nn na Wa p q in EC. fold (VE m0 l Fb) in EC. fold V in EC.
  assert (Eb : Z.of_nat (N.to_nat (bneed P0)) = b) by (unfold b; (clear - P0; lia)).
  assert (Egb : Z.of_nat (Z.to_nat g - N.to_nat (bneed P0)) = g - b) by (clear - Eb G1 G2 G5 N4 P0 b g h ka l nn p q; lia).
  rewrite Egb in EC. rewrite !Z2Nat.id in EC by (first [clear - Egb G1 G2 G5 N4 P0 b g h ka l nn p q; lia | clear - G5 N4 h ka l nn p q; lia | lia]). fold I need in EC.
  specialize (EC HK eq_refl HZ ltac:((clear - Eb Egb G1 G2 G5 N4 P0 b g h ka l nn p q; lia))).
  assert (M4 : ((Z.to_nat g - N.to_nat (bneed P0)) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  specialize (EC M4 G3 G4 ltac:((clear - G3 G5 I N4 Q1 h ka l need nn p q; lia)) Q1 Q2 Q3 Q4).
  destruct EC as (_ & _ & s' & np & B1 & B2 & B3 & B4 & B5 & B6).
  exists s', np. split; [exact B1|]. split; [exact B2|]. split; [exact B5|].
  destruct (parent_law q s' ltac:(unfold q; (clear - Egb G1 G2 N4 P0 b g ka l nn p q; lia)) ltac:(clear - B1 q;lia) B4) as (HKp & _).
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
End lin3e112_join.

Module lin3e121_lev.
Import List Znumtheory Zpow_facts lin3e17_law lin3e109_num lin3e106_link lin3k_phi lin3e16_child lin3e22_chk lin3e65_const lin3e69_lci lin3e35_kap
 lin3e56_memo lin3e72_ind lin3e23_end lin3e51_wakef lin3e84_seq lin3e72_join lin3e70_step lin3e96_ind lin3e109_alt lin3e112_eb lin3e112_cls
 lin3e112_join lin3e106_ev.
Local Open Scope Z_scope.
Theorem lam_mod4 m Fb1 : Nat.even m = false -> LamL m Fb1 mod 4 = 0.
Proof.
  intro Em. destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  pose proof (FbStop_real m Fb1 Em) as HF.
  destruct (even_premises (S m) (seqL m) (FbStop m Fb1) Hm He HR HF) as (_ & G1 & G2 & _). cbv zeta in G1, G2.
  assert (Egb : Z.of_nat (Z.to_nat (gE m) - N.to_nat (bneed (P0K (S m + 2)))) = gE m - Z.of_N (bneed (P0K (S m + 2)))) by lia.
  assert (HgB : (N.to_nat (bneed (P0K (S m + 2))) <= Z.to_nat (gE m))%nat) by lia.
  assert (Hg4 : ((Z.to_nat (gE m) - N.to_nat (bneed (P0K (S m + 2)))) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  pose proof (g_mod4 (S m) (seqL m) Hm He HR (FbStop m Fb1) HF _ HgB Hg4) as Hg1.
  exact (lamE_mod4 (S m) (seqL m) Hm He HR (FbStop m Fb1) HF _ (IE m Fb1) Hg1).
Qed.
Lemma tA_pos m (Fb1 : N) : Nat.even m = false -> 0 <= tAzE (seqL m).
Proof.
  intro Em. destruct (eb_seq m Fb1 Em) as (_ & Q2 & Q3 & _ & _ & Hg & _ & _). cbv zeta in Q2, Q3.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  pose proof (FbStop_real m Fb1 Em) as HF.
  destruct (even_premises (S m) (seqL m) (FbStop m Fb1) Hm He HR HF) as (_ & _ & _ & _ & _ & G5 & _). cbv zeta in G5.
  pose proof (ClE_pos (S m) (seqL m) Hm He HR (FbStop m Fb1) HF) as CP.
  destruct (re_basic (S m) (seqL m) Hm He HR) as (Pa & A21 & _).
  assert (EaS : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  unfold lin3e16_child.FF in Q2.
  rewrite EaS in Q3.
  set (w := 4 ^ Z.of_nat (2 * lp (seqL m) + 4 + 2)) in *. set (g := gE m) in *. set (h := hE m) in *.
  set (cl := ClE (S m) (seqL m)) in *. set (a := aL (S m)) in *. set (tA := tAzE (seqL m)) in *.
  clearbody w g h cl a tA. lia.
Qed.
Theorem eb_gapL m Fb1 : Nat.even m = false ->
  cFS m + 4100 <= aEB m Fb1 /\ (aEB m Fb1 - cFS m - 4) mod 4 = 1 /\ 0 <= aEB m Fb1.
Proof.
  intros Em. set (p' := lp (seqL (S m))). pose proof (tA_pos m Fb1 Em) as TP.
  destruct (eb_seq m Fb1 Em) as (_ & _ & _ & L1 & L2 & _ & _ & _). cbv zeta in L1, L2.
  pose proof (lam_mod4 m Fb1 Em) as LM.
  destruct (even_S m Em) as [He Hm]. pose proof (memo_seq_closed m) as HR.
  destruct (re_basic (S m) (seqL m) Hm He HR) as (Pa & A21 & _).
  assert (Ep' : p' = (qE m - 1)%nat) by (unfold p'; rewrite lp_S; lia).
  pose proof (lin3e17_law.LpN_Z p') as EL. fold (LN_ p') in EL.
  replace (S p') with (qE m) in EL by lia.
  assert (EaS : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  pose proof (pow4_lin (qE m - 10)) as PL.
  assert (E4 : 4 ^ Z.of_nat (qE m) = 1048576 * 4 ^ Z.of_nat (qE m - 10)).
  { replace (Z.of_nat (qE m)) with (10 + Z.of_nat (qE m - 10)) by lia. rewrite Z.pow_add_r by (clear - A21 Pa;lia). reflexivity. }
  destruct (aEB_closed m Fb1 Em) as [Ea _]. rewrite Ea.
  unfold cFS. rewrite (tAS_oddm m Em). fold p'. rewrite EaS.
  set (w := 4 ^ Z.of_nat (qE m)) in *. set (w0 := 4 ^ Z.of_nat (qE m - 10)) in *.
  set (Lam := LamL m Fb1) in *. set (tA := tAzE (seqL m)) in *.
  set (a := aL (S m)) in *. set (Ln := LN_ p') in *.
  clearbody Lam tA a Ln w0.
  split; [lia|]. split; [clear L1 L2 E4 PL EL; clearbody w; lia|]. clear - E4 EL Ea L1 LM PL Pa TP w;lia.
Qed.
Theorem eb_far m Fb1 : Nat.even m = false ->
  let p' := lp (seqL (S m)) in let Fb := Fb0of m (aEBN m Fb1) in
  (4100 <= Fb)%N /\ ((Fb - 4) mod 4 = 1)%N /\ cFS m <= Z.of_N (aEBN m Fb1) /\
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat (S (qE m)) + 16 ^ Z.of_nat p' <= EvEK p' (lin3e23_end.x0N (S (S m) + 2)).
Proof.
  intros Em p' Fb. destruct (eb_gapL m Fb1 Em) as (G1 & G2 & G3). destruct (eb_class m Fb1 Em) as (_ & _ & C3). cbv zeta in C3. fold p' in C3.
  set (aa := aEB m Fb1) in *. set (cf := cFS m) in *.
  assert (EFb : Z.of_N Fb = aa - cf).
  { unfold Fb. rewrite Fb0of_eq. fold cf. lia. }
  assert (EF : Z.of_N (Fb - 4) = aa - cf - 4) by lia.
  split; [lia|]. split; [|split; [lia|rewrite EF; exact C3]].
  apply N2Z.inj. rewrite N2Z.inj_mod, EF. change (Z.of_N 4) with 4. rewrite G2. reflexivity.
Qed.
End lin3e121_lev.

Module lin3e200_size.
Import lin3d27_death lin3e35_kap lin3e84_seq lin3e96_ind lin3e137_cnt lin3b1_jump lin3e17_val lin3e17_law lin3e197_turn lin3e197_bounds lin3e197_dash
 lin3e72_ind lin3e69_lci lin3e65_const lin3e121_lev lin3e79_room lin3e22_chk lin3e76_gap lin3e74_c0 lin3e91_irr lin3e48_abse lin3e72_join lin3e112_cls
 lin3e69_seq lin3e56_memo lin3e74_run lin3e74_cyc lin3e200_scale lin3e112_join.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma sum_bound q : Z.of_N (sumN (dtsN q)) <= 3 * 4^Z.of_nat q.
Proof.
 induction q;[cbn;lia|]. cbn [dtsN sumN]. rewrite lin3e0_fastphi.LpF_eq.
 pose proof (lin3e17_law.LpN_Z q) as H.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in H |- * by lia. lia.
Qed.
Lemma upper t q e b : (q=t+2)%nat -> b>=0 ->
 absI (e-b) (dtsN q) <= 16 * 4^Z.of_nat t * e + 32 * 4^Z.of_nat t.
Proof.
 intros Q B. rewrite absI_aff,dtsN_length. pose proof (absI_dts q) as D.
 pose proof (Z.pow_nonneg 16 (Z.of_nat q) ltac:(lia)).
 pose proof (Z.mul_nonneg_nonneg (4^Z.of_nat q) b (Z.pow_nonneg 4 (Z.of_nat q) ltac:(lia)) ltac:(lia)).
 assert (E:4^Z.of_nat q=16*4^Z.of_nat t).
 { rewrite Q,Nat2Z.inj_add,Z.pow_add_r by lia. rewrite Z.mul_comm. reflexivity. }
 rewrite E in *. rewrite Z.mul_sub_distr_l. lia.
Qed.
Definition base n := 4^Z.of_nat (lp (seqL (S n))).
Lemma facts n :
 let t := lp (seqL (S n)) in let x := base n in
 1000000<=x /\ 3*Z.of_nat t+1<=x /\
 P0K (S (S n)+2)=(2*t+3)%nat /\ S (qE n)=(t+2)%nat.
Proof.
 intros t x. destruct (memo_seq_closed (S n)) as (_ & A & B & _).
 split; [apply (P4_big (S (S n)) (seqL (S n)) ltac:(lia) A B)|].
 split;[apply lin3e137_cnt.pow4_lin|].
 split;[apply (P0K_real (S (S n)) (seqL (S n)) ltac:(lia) A B)|unfold t;rewrite lp_S;lia].
Qed.
Lemma square t : 16^Z.of_nat t = 4^Z.of_nat t * 4^Z.of_nat t.
Proof. now rewrite <- Z.pow_mul_l. Qed.
Lemma narrow n b :
 let t := lp (seqL (S n)) in let q:=S (qE n) in let x:=base n in
 Z.of_N (b-4)+4^Z.of_nat q+16^Z.of_nat t <= EvEK t (lin3e23_end.x0N (S (S n)+2)) ->
 100*(x*x) <= gDeath (S (S n)) (seqL (S n)) b (dtsN q) <= 80000*(x*x)*x.
Proof.
 intros t q x H.
 set (m:=S (S n)). set (l:=seqL (S n)). set (p:=P0K (m+2)).
 assert (M:(1<=m)%nat) by (unfold m;lia).
 pose proof (memo_seq_closed (S n)) as R.
 pose proof (na_seq (S n)) as N.
 destruct (facts n) as (X & L & P & Q). fold m in P. fold q t p x in X,L,P,Q.
 pose proof (absI_big m l M R b q ltac:(lia) H) as U.
 destruct (EV0_bd m l M R N) as [_ F].
 pose proof (EV0_15 m l M R N) as E.
 destruct R as (_ & A & B & _).
 pose proof (lev_pa m l M A B) as T.
 fold l in t. fold t in E,U,T,F.
 rewrite (square t) in E,U,H. unfold base in x; fold l t in x;fold x in E,U,H,F.
 set (e:=EvEK t (lin3e23_end.x0N (m+2))) in *.
 pose proof (upper t q e (Z.of_N (b-4)) Q ltac:(lia)) as V. fold x in V.
 pose proof (sum_bound q) as D.
 assert (Y:4^Z.of_nat q=16*x).
 { rewrite Q,Nat2Z.inj_add,Z.pow_add_r by lia. rewrite Z.mul_comm. reflexivity. }
 rewrite Y in D,H.
 pose proof (LpN_Z t) as I. rewrite Nat2Z.inj_succ,Z.pow_succ_r in I by lia. fold x in I.
 pose proof (KdU_bnd p ltac:(rewrite P;lia)) as J.
 pose proof (LpN_Z p) as K.
 replace (Z.of_nat (S p)) with (4+(Z.of_nat t+Z.of_nat t)) in K by lia.
 rewrite !Z.pow_add_r in K by (clear - Q T m q t;lia). change (4^4) with 256 in K. fold x in K.
 pose proof (Kd_nonneg p) as W.
 assert (O:0<=lin3d25_comp.Uout p).
 { rewrite <- lin3d25_window.UoN_eq. unfold lin3d25_window.UoN. clear - p;lia. }
 apply (sandwich (Z.of_nat t) (aL m) x e (EvEK t (lin3e23_seq.xqN (m+2) 0))
    (Z.of_N b) (absI (e-Z.of_N (b-4)) (dtsN q)) (Z.of_N (sumN (dtsN q)))
    (Z.of_N (LpN t)) (Kd p+lin3d25_comp.Uout p)); try assumption.
 all: try (clear - J K;lia).
 all: try (clear - L;lia).
 all: try (clear - W O;lia).
 all: try (clear - D;lia).
 all: try (clear;unfold aL; lia).
 - fold m e in H. clear - H X. assert (0<=x*x) by (apply Z.mul_nonneg_nonneg;lia). lia.
 - unfold gDeath,Fb1I,LN_. rewrite dtsN_length. fold t p e m l. clear - Q. lia.
Qed.
Theorem train_margin n Fb1 G gd :
 Nat.even n = false ->
 let p:=P0K (S (S n)+2) in let x:=base n in
 permit p G ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n Fb1)) (dtsN (S (qE n))) ->
 (12*wide p<=gd)%nat /\ Z.of_nat gd+100*x<afterE p G /\ Z.of_nat gd+120000*(x*x)*x+100*x<afterE p G.
Proof.
 intros E p x H B.
 destruct (facts n) as (X & L & P & Q). fold x p in X,L,P.
 destruct (eb_far n Fb1 E) as (_ & _ & _ & F).
 destruct (narrow n (Fb0of n (aEBN n Fb1)) F) as [D U]. fold x in D,U.
 rewrite <- B in D,U. clear B F Q.
 split.
 - unfold wide. pose proof (Z.mul_le_mono_nonneg_r 1 x x ltac:(lia) ltac:(lia)). lia.
 - destruct (shrink_info p G H) as (_ & R & I).
   assert (A:4^Z.of_nat (p-1)=16*(x*x)).
   { replace (p-1)%nat with (2+(lp (seqL (S n))+lp (seqL (S n))))%nat by lia.
     rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia. reflexivity. }
   rewrite A,R in I. fold (afterI p G) in I.
   pose proof (absI_dts (p-1)) as J. rewrite square,A in J.
   assert (N:0<=x*x*x) by (repeat apply Z.mul_nonneg_nonneg;lia). enough (200000*(x*x)*x+100*x<afterE p G) by lia.
   apply (train_scale x (afterI p G) _ (absI 0 (dtsN (p-1))) X ltac:(lia) J).
   unfold afterE. rewrite absI_aff,dtsN_length,A. reflexivity.
Qed.
End lin3e200_size.

Module lin3e212_upper.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e35_kap lin3e36_res lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word
 lin3e107_cfold lin3e136_gap lin3e196_short lin3e17_val lin3c3_marker lin3e51_wake lin3e197_turn lin3e204_marker lin3e38_lvk lin3e82_tok lin3e48_abse
 lin3e205_arrival lin3e204_end lin3e205_pair lin3e51_sweepv lin3e208_value lin3e208_gaps lin3e203_ret lin3e203_train lin3e209_supply lin3e209_drop
 lin3e136_dv lin3e200_size lin3e93_sweep.
Local Open Scope nat_scope.
Lemma train_cost hs : N.of_nat (tlenN hs) = (6 * N.of_nat (length hs) + lin3e48_abse.sumN hs)%N.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [tlenN length lin3e48_abse.sumN]. lia. Qed.
Lemma train_budget p X n g : 10<=p -> length X=2*p+3 ->
 (Z.of_nat n<=65*p4 (S p))%Z -> (Z.of_nat g<=1000*p4 (S p))%Z ->
 (Z.of_nat (n+cl K1 [0%nat] X+g+(tlenN (dtsN (S (S p)))+(14+payDb p))) <= p4 (S (tsize p)))%Z.
Proof.
 intros A L B D.
 pose proof (train_cost (dtsN (S (S p)))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S (S p))) as C. rewrite <-p4_eq,base_scale in C.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as M. rewrite <-p4_eq in M.
 rewrite cl_P by (discriminate || reflexivity). cbn [hc tlen kT tc length].
 pose proof (lin3e35_cst.cellsW_le X).
 assert (F:(4096*p4 (S p)<=p4 (S (tsize p)))%Z).
 { replace (4096*p4 (S p))%Z with (p4 (S (S (S (S (S (S (S p)))))))) by (rewrite !base_scale;lia).
   rewrite !p4_eq. apply Z.pow_le_mono_r;unfold tsize;lia. }
 unfold payDb. lia.
Qed.
Theorem bounded_down q W V g n :
 2<=q -> active q W V -> (12*Z.of_nat q<=V)%Z -> (power q<=Z.of_nat g)%Z ->
 (Z.of_nat (n+cl KV [0%nat] W)<=p4 (S q))%Z ->
 forall l r, exists y, (p4 (S q)<=Z.of_nat y<=3*p4 (S q))%Z /\
 cfgK KV [0] W l n ([S0]^^g *> r) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train q (remains q V g) r).
Proof.
 intros H A B C T l r. destruct (covers _ _ _ _ H A C) as (M & D).
 destruct A as [L E]. pose proof (Ew_ub W) as U. rewrite L,E,<-p4_eq in U.
 assert (J:Rep (KV,[0],q,(V-Z.of_nat g)%Z) W (N.of_nat g)).
 { split;[intro F;rewrite F in L;cbn in L;lia|].
   split;[exact L|]. split; [reflexivity|]. unfold Eh;cbn [hv];lia. }
 destruct (death_V 0 q _ W _ H J ltac:(lia) ltac:(lia) D l n r) as (y & R & Y).
 rewrite Nat2N.id in R. exists y. split; [lia|exact R].
Qed.
Theorem bounded_drop ka i x y u c X n :
 3<=ka -> S (S (S i))<=i0K ka -> (0<atV ka i)%Z ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 c<=4 -> length X=2*P0K ka+3 -> Ew X=arriveV ka (S (S i)) ->
 (Z.of_nat n<=65*p4 (S (P0K ka)))%Z ->
 forall l r, exists v, (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z /\
 arrival4 ka (S (S i)) u c X n l (restE (S (PbK ka)) (endI ka i x y) r) -[tm]->*
 lin3w_wipe.CHr l [2;v] [Tp]
  (end_train (tsize (P0K ka)) (afterV ka i x y u c) (mk6 *> r)).
Proof.
 intros H J V Y U C L E N0 l r.
 pose proof (before_train ka (S (S i)) u c H ltac:(lia) C U) as B.
 pose proof (supply ka i x y H V Y) as D.
 pose proof (high_value ka (S (S i)) H ltac:(lia)) as A.
 pose proof (Ew_ub X) as Q. rewrite L,E,<-p4_eq in Q.
 pose proof (PZ ka H). pose proof (lZ ka H).
 set (a:=S (S i)) in *. set (p:=P0K ka) in *.
 set (g:=gap4 ka a u c) in *.
 set (I:=(arriveV ka a-Z.of_nat g)%Z).
 set (b:=payDb p) in *. set (h:=beyondDb ka i x y) in *.
 pose proof (easy_train p I (N.of_nat b) ltac:(lia)
   ltac:(unfold I;lia) ltac:(unfold I;lia) ltac:(unfold b,payDb;lia)) as T.
 assert (M: Rep (K1,[0],2*p+3,I) X (N.of_nat g)).
 { split; [intro R;subst X;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|].
   unfold I,Eh. cbn [hv]. lia. }
 destruct (lin3f79_base.vobjXC_ok _ (OT (dtsN (S (S p))) (N.of_nat b)) _ T _ _ M l n ([S0]^^(h-b) *> mk6 *> r)) as (W & G & j & P & R & Count).
 rewrite nat_N_Z in P,R.
 change (Rep (KV,[0],tsize p,(markV p I-Z.of_nat b)%Z) W G) in P.
 destruct P as (_ & Len & _ & Val). unfold Eh in Val. cbn [hv] in Val.
 pose proof (grown p I ltac:(lia) ltac:(unfold I;lia)) as Z. fold b in Z.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (tsize p+3)) ltac:(clear;lia) ltac:(clear - p;lia)) as Pos. fold (power (tsize p)) in Pos.
 pose proof (train_budget p X n g ltac:(lia) L N0 (proj2 B)) as Bound.
 cbn [clS olen1] in Count. rewrite !Nat2N.id in Count.
 destruct (bounded_down (tsize p) W (Ew W) (N.to_nat G+(h-b)) j ltac:(unfold tsize;lia)
   (conj Len eq_refl) ltac:(lia) ltac:(lia) ltac:(unfold b in Count; lia) l (mk6 *> r)) as (v & F & S1).
 exists v. split;[exact F|].
 unfold afterV. cbv zeta. fold p a g I h.
 unfold remains in S1 |- *.
 replace (markV p I - Z.of_nat h)%Z with (Ew W-Z.of_nat (N.to_nat G+(h-b)))%Z by lia.
 cbn [objsV] in R. rewrite !Nat2N.id,dts_dtsN in R.
 change (dts (S (S p))) with (6*Lp (PbK ka)::dts (PbK ka)) in R.
 unfold arrival4,restE. replace (S (PbK ka)-1) with (PbK ka) by lia.
 unfold h,beyondDb in R. fold (beyondDb ka i x y) in R |- *. fold h.
 rewrite zsplit in S1.
 eapply evstep_trans;[|exact S1].
 replace h with (b+(h-b)) at 1 by lia. rewrite zsplit. exact R.
Qed.
End lin3e212_upper.

Module lin3e216_room.
Import lin3r_rules lin3t_round lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e107_cfold lin3e136_gap lin3e17_val lin3e190_merge lin3e38_lvk
 lin3e212_upper lin3e197_turn lin3e197_bounds lin3e197_dash lin3e200_size lin3e201_law lin3e51_wakef lin3e203_parent lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition frozenLen t := length (fzBL (front t) 0)+1+needed t.
Lemma frozen_bound t : 20<=t ->
 (Z.of_nat (frozenLen t)<=8*p4 (front t))%Z.
Proof.
 intro H. destruct (layout _ H) as (_ & Y & _ & E & F).
 unfold frozenLen,fzBL. rewrite !length_app,flat_len,E,!lpow_length.
 cbn [rl rtl length] in F |- *.
 pose proof (p4_Lp (front t-1)) as L.
 replace (S (front t-1)) with (front t) in L by (unfold front;lia).
 pose proof (lin3e38_lvk.p4_lin (front t) ltac:(unfold front;lia)) as R.
 rewrite <-p4_eq in R. assert (20<=front t) by (unfold front;lia). lia.
Qed.
Lemma compare_p4 p q : p<=q -> (p4 p<=p4 q)%Z.
Proof. intros. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma span_limit p G : 5<=p -> permit p G ->
 (Z.of_nat (span p G)<=16*p4 (S p))%Z.
Proof.
 intros HP H. destruct (shrink_info _ _ H) as (_ & _ & S1).
 pose proof H as (P & _).
 destruct (W0_facts p ltac:(lia)) as (_ & L & _).
 pose proof (Ew_ub (W0 p)) as E. rewrite L,<-p4_eq in E.
 pose proof (lin3e35_cst.cellsW_le (W0 p)) as C. rewrite L in C.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (train_cost (dtsN (p-1))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (p-1)) as U.
 pose proof (compare_p4 (p-1) (S p) ltac:(lia)) as A. rewrite p4_eq in A at 1.
 unfold span. rewrite <-dts_dtsN,trainL_len,cl_P by (discriminate || reflexivity).
 cbn [hc tlen kT tc length]. rewrite L. lia.
Qed.
Lemma full_limit t p G gd W n :
 20<=t -> wide p=4*t+7 -> permit p G -> out_spec p G W n ->
 (Z.of_nat gd<=afterE p G)%Z ->
 (Z.of_nat (span p G+gd+frozenLen t)<=p4 (S (sizeV t)))%Z.
Proof.
 intros H M A (L & E & _) D.
 pose proof (span_limit p G ltac:(unfold wide in M;lia) A).
 pose proof (Ew_ub W) as X. rewrite L,E,<-p4_eq in X.
 pose proof (frozen_bound t H).
 pose proof (compare_p4 (front t) (S (wide p)) ltac:(unfold front;lia)).
 pose proof (compare_p4 (S p) (S (wide p)) ltac:(unfold wide;lia)).
 pose proof (compare_p4 (S (S (S (S (wide p))))) (S (sizeV t)) ltac:(unfold sizeV;lia)) as J.
 rewrite !base_scale in J. lia.
Qed.
Lemma frozen_mass t g X m W n :
 (forall l r,
 cfgR l m (regP [0] X) (tc t1 *> [S0]^^2 *> fzB (front t) ([S1] *> [S0]^^(needed t+g) *> r)) -[tm]->*
 cfgK KV [0] W l n ([S0]^^g *> r)) ->
 n+cl KV [0] W=full K1 [0] X m 2+frozenLen t.
Proof.
 intro R.
 pose proof (conserve_K K1 [0] X m
   ([S0]^^2 ++ fzBL (front t) 0 ++ [S1] ++ [S0]^^(needed t+g))
   KV [0] W n ([S0]^^g)) as T.
 assert (P:n+cl KV [0] W+length ([S0]^^g)=
 m+cl K1 [0] X+length ([S0]^^2 ++ fzBL (front t) 0 ++ [S1] ++ [S0]^^(needed t+g))).
 { apply T. intros l r. rewrite !Str_app_assoc,<-fzB_L. apply R. }
 rewrite !length_app,!lpow_length in P. unfold full,frozenLen. cbn [length] in P. lia.
Qed.
End lin3e216_room.
