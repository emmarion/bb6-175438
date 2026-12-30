(* 6 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d18_to_d26_hand d25_to_s5_absorb d27_to_d36_late e0_to_e0_fastphi e101_to_e106_link
 e109_to_e112_eb e131_to_f79_base e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e17_to_e54_endl e201_to_e203_parent e21_to_e196_balance
 e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e37_to_e127_toti e50_to_e54_e3end e56_to_e84_odd e61_to_e112_gap e63_to_e72_lev e70_to_e84_gen e72_to_e76_num
 e74_to_e76_ev e74_to_e91_irr e74_to_e96_ind e77_to_e98_inst e93_to_e191_boundary e94_to_e109_gh e98_frz0_to_wake e98_to_e106_ev e9_to_e16_pi r_to_t_count.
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
Notation IE m := (VE (S m) (seqL m) - (gE m - Z.of_N (bneed (P0K (S m + 2)))))%Z.
Notation LamL m := (LamE (S m) (seqL m) (Z.to_nat (gE m)) (IE m)).
Notation aEB m :=
  (tAzE (seqL m) + 3 * LamL m - 3 * Z.of_nat (lin3d14_kappa.SW (qE m)) - 6 * Z.of_nat (qE m) - 2)%Z.
Notation kEB m :=
  (- 4 * LamL m + 4 * Z.of_nat (lin3d14_kappa.SW (qE m)) + 12 * Z.of_nat (qE m) + 29)%Z.
Definition eb_seq m (Em : Nat.even m = false) :=
  even_premises (S m) (seqL m) (proj2 (even_S m Em)) (proj1 (even_S m Em)) (memo_seq_closed m).
Theorem eb_gap m s' np sp : Nat.even m = false ->
  (1 <= s' <= 2 * Lp (qE m))%nat -> UO (qE m) t1 s' = LamL m -> NF (blkS (qE m) s') ->
  Z.of_nat np = tAzE (seqL m) - 3 * Z.of_nat s' ->
  N.of_nat sp = stOf (S (qE m)) (hbS (qE m) s') (idx (blkS (qE m) s' ++ [pD])) ->
  Z.of_N (aE sp np) = aEB m.
Proof.
  intros Em Hs EU HN Enp Esp.
  pose proof (par_gap (qE m) s' sp ltac:(lia) Hs HN Esp) as G. rewrite EU in G.
  unfold aE. rewrite nat_N_Z. lia.
Qed.
Theorem eb_cells m s' sp : Nat.even m = false ->
  (1 <= s' <= 2 * Lp (qE m))%nat -> UO (qE m) t1 s' = LamL m -> NF (blkS (qE m) s') ->
  N.of_nat sp = stOf (S (qE m)) (hbS (qE m) s') (idx (blkS (qE m) s' ++ [pD])) ->
  phiO (S (qE m)) sp = (2 :: (hdd (hbS (qE m) s') :: dg (blkS (qE m) s') ++ [0; 1]) ++ [0])%nat ->
  Z.of_nat (lin3e51_blife.clO (S (qE m)) sp) - 3 * Z.of_nat sp = kEB m.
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
Theorem aEB_closed m : Nat.even m = false ->
  aEB m = tAzE (seqL m) + 3 * LamL m - 9 * Z.of_nat (qE m) + 1 /\
  kEB m = - 4 * LamL m + 16 * Z.of_nat (qE m) + 25.
Proof. intro Em. rewrite (SW_qE m Em). split; lia. Qed.
End lin3e112_cls.

Module lin3e112_join.
Import List Znumtheory Zpow_facts lin3e94_trunc lin3e98_inst lin3e106_link lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d18_frame lin3e16_child
 lin3e25_body lin3e65_const lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res
 lin3e21_res lin3e51_wakef lin3e9_inv lin3e17_any lin3e106_ev lin3e84_seq lin3e72_join lin3e70_step lin3e96_ind lin3e101_hand lin3e109_alt lin3e109_gh
 lin3e109_cst lin3e93_sweep lin3e82_word lin3e15_psi lin3e50_sweep lin3b1_jump lin3s7_blk lin3e112_cls
 lin3e95_even lin3e95_end lin3e95_wake lin3e98_real lin3e106_cons lin3e101_link lin3e91_sweep lin3e58_eb lin3e55_off lin3e55_chk lin3e77_real lin3r20_round lin3c3_marker.
Local Open Scope Z_scope.
Lemma endE1 Z P l n r : okG Z -> length Z = P ->
  cfgK K1 [] Z l n r = rden (FE P t1, idx Z, N.of_nat n) l r.
Proof.
  intros HZ HL. destruct (okG_blk Z HZ) as (_ & Hlt & HB). rewrite HL in Hlt, HB.
  unfold cfgK, rden. cbn [isV rin tin kT phiFN]. unfold phiEN. rewrite Nat2N.id, blkFast_eq, HB. reflexivity.
Qed.
Lemma Fin_trailR Gs : forall v, Fin v -> Fin (trailR Gs v).
Proof. induction Gs as [|G Gs IH]; intros v Hv; [exact Hv|]. cbn [trailR]. apply Fin_app, Fin_pow, IH, Hv. Qed.
Lemma endO0 W P l n r : length W = P -> (5 <= LpN P)%N -> W = blkN P (LpN P - 4) ->
  cfgK K1 [0%nat] W l n r = rden (FO P t1, 2 * LpN P - 3, N.of_nat n)%N l r.
Proof.
  intros HL H5 ->. unfold cfgK, rden. cbn [isV rin tin kT phiFN]. unfold phiON.
  replace (2 * LpN P - 3 =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
  replace (2 * LpN P - 3 <=? LpN P)%N with false by (symmetry; apply N.leb_gt; lia).
  rewrite Nat2N.id, blkFast_eq. replace (2 * LpN P - 3 - LpN P - 1)%N with (LpN P - 4)%N by lia. reflexivity.
Qed.
Notation GE m :=
  (Z.to_nat (hE m - (4 * IE m + 12 * Z.of_nat (lp (seqL m)) + 68)) - lin3e58_hand.hcost (qE m))%nat.
Notation WcE m := (blkN (qE m - 1) (LpN (qE m - 1) - 4)).
Notation scE m := ((K1, [0%nat], (qE m - 1)%nat, Ew (WcE m) - Z.of_nat (GE m)) : sst).
Notation aEBN m := (Z.to_N (aEB m)).
Theorem EB_join m n Gx R cf : Nat.even m = false ->
  let l := seqL m in let q := qE m in let ka := (S m + 2)%nat in let P0 := P0K ka in
  let na := nk P0 (dK ka) (G0K ka) (nnE m) in let Wa := Wk P0 (dK ka) (G0K ka) (nnE m) in
  (1 <= n)%nat ->
  TrS ka (nnE m) n Gx R (resN (LE l) [(na, Wa)]) cf ->
  exists s' np, (1 <= s' <= 2 * Lp q)%nat /\ UO q t1 s' = LamL m /\ NF (blkS q s') /\
    Z.of_nat np = tAzE l - 3 * Z.of_nat s' /\
    progress tm cf (rden (FO (q - 1) t1, 2 * LpN (q - 1) - 3, 2)%N (ls (Lpin m) (Kpar q s' ++ [O; np]))
      ([S0]^^(GE m) *> rrOf ka (nnE m) n Gx R)).
Proof.
  intros Em l q ka P0 na Wa Hn1 HI.
  set (m0 := S m). set (p := lp l). set (nn := (kOf l - i0K ka)%nat).
  set (V := VE m0 l). set (b := Z.of_N (bneed P0)). set (g := gOf ka nn). set (h := hOf ka nn).
  set (I := V - (g - b)). set (need := 4 * I + 12 * Z.of_nat p + 68).
  destruct (even_S m Em) as [He Hm]. fold m0 in He, Hm.
  pose proof (memo_seq_closed m) as HR. fold l m0 in HR.
  destruct (eb_seq m Em) as (Room & Cost & Mod & L & _ & Land & G3 & G4 & N4 & G1 & G2 & G5 & _).
  change (need + Z.of_nat (lin3e58_hand.hcost q) <= h) in Room.
  change (16 * FF (2 * p + 4) <= ZcE m0 l (Z.to_nat g) I + 1) in Cost.
  change (4 * 4 ^ Z.of_nat q + 3 * Z.of_nat q + 3 <= LamE m0 l (Z.to_nat g) I) in L.
  assert (HG4 : 4 <= LamE m0 l (Z.to_nat g) I) by (pose proof (lin3e112_eb.pow4_lin q); clear - L H; lia).
  change (4 <= nn)%nat in N4; change (b + 12 * Z.of_nat q <= g) in G1; change ((g - b) mod 4 = 1) in G2.
  change (8 * Z.of_nat q <= I) in G3; change (I + 9 <= 4 * 4 ^ Z.of_nat q) in G4; change (32 * Z.of_nat q + 28 <= h) in G5.
  pose proof HR as (_ & HN & HL & _). destruct (fits_even m0 l Hm He HN HL) as (FT & _).
  assert (Hk : (3 <= ka)%nat) by (unfold ka; (clear - Hm m0;lia)).
  destruct (trs_shape ka nn Hk FT n Gx R _ cf N4 Hn1 ltac:(fold g; (clear - G1 G2 N4 P0 b g ka l nn p q;lia))
    ltac:(fold h; (clear - G5 N4 h ka l nn p q;lia)) HI) as (Ktop & r0 & -> & HK & HZ).
  set (rr := rrOf ka nn n Gx R) in *. fold g h P0 in HZ.
  assert (HFin : Fin rr).
  { unfold rr, rrOf. apply Fin_trailR. apply (Fin_app ([S1]^^6)), Fin_pow, Fin_den. }
  assert (Eb : Z.of_nat (N.to_nat (bneed P0)) = b) by (unfold b; (clear - P0; lia)).
  assert (Egb : Z.of_nat (Z.to_nat g - N.to_nat (bneed P0)) = g - b) by (clear - Eb G1 G2 G5 N4 P0 b g h ka l nn p q; lia).
  assert (Hg : (N.to_nat (bneed P0) <= Z.to_nat g)%nat) by (clear - Eb Egb G1 G2 G5 N4 P0 b g h ka l nn p q; lia).
  assert (M4 : ((Z.to_nat g - N.to_nat (bneed P0)) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  assert (Hroom : need + Z.of_nat (lin3e58_hand.hcost q) <= Z.of_nat (Z.to_nat h)) by (rewrite Z2Nat.id by lia; exact Room).
  assert (Hb : need <= Z.of_nat (Z.to_nat h)) by lia.
  assert (Hh : (32 * q + 28 <= Z.to_nat h)%nat) by (clear - G3 G5 I N4 Room h ka l need nn p q; lia).
  pose proof (end_even_law m0 l Ktop [Tp] r0 (Z.to_nat g) (mk6 *> [S0]^^(Z.to_nat h) *> rr) Hm He HR) as EL.
  cbv zeta in EL. specialize (EL HK eq_refl HZ).
  replace (S (S (lp l)) + lp l + 3)%nat with (2 * lp l + 5)%nat in EL by lia.
  destruct (spec_even m0 l Hm He HR) as (_ & Hok & Hi & HLn & _).
  replace (S (S (lp l)) + lp l + 3)%nat with (2 * lp l + 5)%nat in HLn by lia.
  pose proof (Nfz_real (m0 + 2) ltac:(lia)) as ENf. change (N.of_nat (lin3e98_frz0.Nfz P0) = bneed P0) in ENf.
  pose proof (zc_gen _ (LbotE l) (2 * p + 5) true (ZfE l) _ _ P0 q V (Z.to_nat g) (N.to_nat (bneed P0)) (Z.to_nat h) rr
      Hok HLn Hi ltac:(unfold q; lia) ltac:(unfold P0, P0K; lia) ltac:(rewrite <- ENf; apply Nat2N.id)
      EL (proj2 (wake_even_law m0 l Hm He HR)) Hg M4) as ZC.
  cbv zeta in ZC. rewrite Egb in ZC. fold I in ZC.
  rewrite (need_even m0 l Hm He HR), (zcgen_even m0 l Hm He HR) in ZC.
  destruct (ZC G3 G4 Hh Hb) as [Z0 R1].
  assert (EZN : Z.of_N (Z.to_N (ZcE m0 l (Z.to_nat g) I)) = ZcE m0 l (Z.to_nat g) I) by (clear - Hg I Z0 b l p q;lia).
  pose proof (LamOf_E m (Z.to_nat g) I _ Em EZN) as ELam. fold l in ELam. pose proof (qL_val m) as Eq. fold l p q in Eq.
  destruct (frozen_to_sweep m (Z.to_N (ZcE m0 l (Z.to_nat g) I)) (Z.to_nat (Z.of_nat (Z.to_nat h) - need)) rr Em HFin)
    as (s' & np & Hs & E1 & _ & HNF & Enp & R2).
  - fold l p. rewrite EZN. exact Cost.
  - rewrite ELam. exact Mod.
  - rewrite ELam. exact HG4.
  - rewrite ELam, Eq. exact Land.
  - rewrite Eq. change (lin3e58_hand.hcost q <= Z.to_nat (Z.of_nat (Z.to_nat h) - need))%nat. clear - Hroom;lia.
  - rewrite ELam, Eq in *. exists s', np. split; [exact Hs|]. split; [exact E1|]. split; [exact HNF|].
    split; [rewrite Enp, (tAS_oddm m Em); reflexivity|].
    rewrite !Z2Nat.id in R1, R2 by lia.
    eapply progress_trans; [exact R1|]. pose proof (leftE m Em) as LE. fold l in LE. rewrite LE. rewrite Z_N_nat in R2. exact R2.
Qed.
End lin3e112_join.

Module lin3e121_lev.
Import List Znumtheory Zpow_facts lin3e17_law lin3e109_num lin3e106_link lin3k_phi lin3e16_child lin3e22_chk lin3e65_const lin3e69_lci lin3e35_kap
 lin3e56_memo lin3e72_ind lin3e23_end lin3e51_wakef lin3e84_seq lin3e72_join lin3e70_step lin3e96_ind lin3e109_alt lin3e112_eb lin3e112_cls
 lin3e112_join lin3e106_ev.
Local Open Scope Z_scope.
Lemma tA_pos m : Nat.even m = false -> 0 <= tAzE (seqL m).
Proof.
  intro Em. destruct (even_S m Em) as [He Hm]. destruct (memo_seq_closed m) as (_ & HN & HL & _).
  pose proof (lin3e72_run.tA_lbE (S m) (seqL m) Hm He HN HL). nia.
Qed.
Theorem eb_class m : Nat.even m = false ->
  let p' := lp (seqL (S m)) in
  cFS m + 4100 <= aEB m /\ (aEB m - cFS m - 4) mod 4 = 1 /\ 0 <= aEB m /\
  (aEB m - cFS m - 4) + 4 ^ Z.of_nat (S (qE m)) + 16 ^ Z.of_nat p' <= EvEK p' (lin3e23_end.x0N (S (S m) + 2)).
Proof.
  intros Em p'. pose proof (tA_pos m Em) as TP.
  destruct (eb_seq m Em) as (_ & _ & LM & L & U & _). cbv zeta in LM, L, U.
  destruct (even_S m Em) as [He Hm].
  destruct (re_basic (S m) (seqL m) Hm He (memo_seq_closed m)) as (Pa & A21 & _).
  destruct (lin3e74_c0.EV0_bd (S (S m)) (seqL (S m)) ltac:(lia) (memo_seq_closed (S m)) (lin3e74_run.na_seq (S m))) as [EB _].
  fold p' in EB. assert (Ep : S p' = qE m) by (unfold p'; rewrite lp_S; lia).
  pose proof (lin3e17_law.LpN_Z p') as EL. fold (LN_ p') in EL. rewrite Ep in EL.
  pose proof (pow4_lin p') as PL.
  assert (E4 : 4 ^ Z.of_nat (qE m) = 4 * 4 ^ Z.of_nat p') by (rewrite <- Ep, Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  assert (E16 : 4 ^ Z.of_nat p' <= 16 ^ Z.of_nat p') by (apply Z.pow_le_mono_l; lia).
  rewrite (proj1 (aEB_closed m Em)), Nat2Z.inj_succ, Z.pow_succ_r by lia.
  unfold cFS. rewrite (tAS_oddm m Em), aL_S. fold p'. lia.
Qed.
Theorem eb_far m : Nat.even m = false ->
  let p' := lp (seqL (S m)) in let Fb := Fb0of m (aEBN m) in
  (4100 <= Fb)%N /\ ((Fb - 4) mod 4 = 1)%N /\ cFS m <= Z.of_N (aEBN m) /\
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat (S (qE m)) + 16 ^ Z.of_nat p' <= EvEK p' (lin3e23_end.x0N (S (S m) + 2)).
Proof.
  intros Em p' Fb. destruct (eb_class m Em) as (G1 & G2 & G3 & C3). cbv zeta in G1, G2, G3, C3. fold p' in C3.
  set (aa := aEB m) in *. set (cf := cFS m) in *.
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
Lemma gap_bound n b :
 let t := lp (seqL (S n)) in let q:=S (qE n) in let x:=base n in
 Z.of_N (b-4)+4^Z.of_nat q+16^Z.of_nat t <= EvEK t (lin3e23_end.x0N (S (S n)+2)) ->
 gDeath (S (S n)) (seqL (S n)) b (dtsN q) <= 80000*(x*x)*x.
Proof.
 intros t q x H.
 set (m:=S (S n)). set (l:=seqL (S n)). set (p:=P0K (m+2)).
 assert (M:(1<=m)%nat) by (unfold m;lia).
 pose proof (memo_seq_closed (S n)) as R.
 pose proof (na_seq (S n)) as N.
 destruct (facts n) as (X & L & P & Q). fold m in P. fold q t p x in X,L,P,Q.
 destruct (EV0_bd m l M R N) as [_ F].
 pose proof (EV0_15 m l M R N) as E.
 destruct R as (_ & A & B & _).
 pose proof (lev_pa m l M A B) as T.
 fold l in t. fold t in E,T,F.
 rewrite (square t) in E,H. unfold base in x;fold l t in x;fold x in E,H,F.
 set (e:=EvEK t (lin3e23_end.x0N (m+2))) in *.
 pose proof (upper t q e (Z.of_N (b-4)) Q ltac:(lia)) as V. fold x in V.
 pose proof (sum_bound q) as D.
 assert (Y:4^Z.of_nat q=16*x).
 { rewrite Q,Nat2Z.inj_add,Z.pow_add_r by lia. rewrite Z.mul_comm. reflexivity. }
 rewrite Y in D,H.
 pose proof (Kd_nonneg p) as W.
 assert (O:0<=lin3d25_comp.Uout p).
 { rewrite <- lin3d25_window.UoN_eq. unfold lin3d25_window.UoN. lia. }
 assert (A0:0<=aL m) by (unfold aL;lia).
 assert (C:0<=x*(76+160*aL m)) by (apply Z.mul_nonneg_nonneg;lia).
 assert (J:x*(828+1440*aL m)<=x*(20*x)) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (x*(20*x)) with (20*(x*x)) in J by ring.
 assert (K:16*x*e<=16*x*(274*(x*x))) by (apply Z.mul_le_mono_nonneg_l;lia).
 replace (16*x*(274*(x*x))) with (4384*(x*x*x)) in K by ring.
 assert (X2:1000000*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (X3:1000000*(x*x)<=x*x*x) by (rewrite (Z.mul_assoc 1000000);apply Z.mul_le_mono_nonneg_r;lia).
 unfold gDeath,Fb1I,LN_. rewrite dtsN_length. fold t p e m l. fold m e in H. lia.
Qed.
(* The irregular arrival only depends on the gap's upper bound and
   its residue. The leading register already represents the difference. *)
Theorem train_margin n G gd :
 Nat.even n = false ->
 let p:=P0K (S (S n)+2) in let t:=lp (seqL (S n)) in
 permit p G ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n)) (dtsN (S (qE n))) ->
 Z.of_nat gd+8*4^Z.of_nat (lin3e201_law.front t-1)<=afterE p G.
Proof.
 intros E p t H B. set (x:=base n).
 destruct (facts n) as (X & L & P & Q). fold x p t in X,L,P.
 destruct (eb_far n E) as (_ & _ & _ & F).
 pose proof (gap_bound n (Fb0of n (aEBN n)) F) as U. fold x in U. rewrite <-B in U.
 destruct (shrink_info p G H) as (_ & _ & I).
 assert (A:4^Z.of_nat (p-1)=16*(x*x)).
 { replace (p-1)%nat with (2+(t+t))%nat by lia.
   rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia. reflexivity. }
 rewrite A in I.
 pose proof (absI_dts (p-1)) as J. rewrite square,A in J.
 replace (lin3e201_law.front t-1)%nat with (6+(t+t+t))%nat by (unfold lin3e201_law.front;lia).
 rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia. change (4^Z.of_nat 6) with 4096.
 change (4^Z.of_nat t) with x.
 assert (N:0<=x*x*x) by (repeat apply Z.mul_nonneg_nonneg;lia).
 enough (200000*(x*x)*x+100*x<afterE p G) by lia.
 apply (train_scale x (afterI p G) _ (absI 0 (dtsN (p-1))) X ltac:(lia) J).
 unfold afterE. rewrite absI_aff,dtsN_length,A. reflexivity.
Qed.
End lin3e200_size.

Module lin3e212_upper.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e35_kap lin3e36_res lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word
 lin3e107_cfold lin3e136_gap lin3e196_short lin3e17_val lin3c3_marker lin3e51_wake lin3e197_turn lin3e204_marker lin3e38_lvk lin3e48_abse
 lin3e205_arrival lin3e204_end lin3e205_pair lin3e51_sweepv lin3e208_value lin3e208_gaps lin3e203_ret lin3e209_supply
 lin3e136_dv lin3e200_size lin3e93_sweep lin3e197_dash.
Local Open Scope nat_scope.
Lemma train_budget p u w : 10<=p ->
 (Z.of_nat u<=60*p4 (S p))%Z -> (Z.of_nat w<=p4 (S p))%Z ->
 (Z.of_nat (u+w+(tlenN (dtsN (S (S p)))+(14+payDb p)))<=p4 (S (tsize p)))%Z.
Proof.
 intros A U W.
 pose proof (train_cost (dtsN (S (S p)))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S (S p))) as C. rewrite <-p4_eq,base_scale in C.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as M. rewrite <-p4_eq in M.
 assert (F:(4096*p4 (S p)<=p4 (S (tsize p)))%Z).
 { replace (4096*p4 (S p))%Z with (p4 (S (S (S (S (S (S (S p)))))))) by (rewrite !base_scale;lia).
   rewrite !p4_eq. apply Z.pow_le_mono_r;unfold tsize;lia. }
 unfold payDb. lia.
Qed.
(* The residual register gap G is already charged. Appending g blanks
   lowers the reading by g and leaves the total token price unchanged. *)
Theorem bounded_down q W V G g n :
 2<=q -> Rep (KV,[0],q,V) W G -> (12*Z.of_nat q<=V)%Z -> (power q<=Z.of_nat g)%Z ->
 (Z.of_nat (n+cl KV [0%nat] W+N.to_nat G)<=p4 (S q))%Z ->
 forall l r, exists y h, (p4 (S q)<=Z.of_nat y<=3*p4 (S q))%Z /\
 h<=g /\ (p4 q<=Z.of_nat h /\ Z.of_nat g<=Z.of_nat h+16*p4 q)%Z /\
 cfgK KV [0] W l n ([S0]^^(N.to_nat G) *> [S0]^^g *> r) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train q h r).
Proof.
 intros H A B C T l r.
 assert (U:(V<=p4 (S q))%Z) by (rewrite p4_eq,p4S,<-p4_eq;exact (proj2 (lin3f79_pot.rep_up _ _ _ _ _ _ A))).
 pose proof (price_bound q V H ltac:(lia)).
 destruct (lin3e136_ev.settle KV q V W G g H A B ltac:(lia) l n r) as (y & Y & _ & R).
 cbn [lin3e136_gap.tofs] in Y. exists y,(remains q V g). split;[lia|].
 unfold remains. split;[lia|]. split;[lia|apply progress_evstep;exact R].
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
 intros HP H. destruct (shrink_info _ _ H) as (_ & _ & A).
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (train_cost (dtsN (p-1))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (p-1)) as U.
 pose proof (compare_p4 (p-1) (S p) ltac:(lia)) as C. rewrite p4_eq in C at 1.
 pose proof (Z.pow_nonneg 4 (Z.of_nat (p-1)) ltac:(lia)). unfold span. lia.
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
End lin3e216_room.
