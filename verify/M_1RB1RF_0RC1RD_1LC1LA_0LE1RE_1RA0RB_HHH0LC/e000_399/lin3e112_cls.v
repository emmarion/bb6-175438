From L3 Require lin3e51_blife lin3e58_hand.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e17_law lin3e98_inst lin3e109_num lin3e106_link.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3d14_kappa lin3d16_epk lin3d18_frame lin3e16_child lin3e22_chk lin3e65_const lin3e69_lci lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e72_ind lin3e74_c0 lin3e74_run lin3e36_res lin3e23_end lin3e9_unit lin3e51_wakef lin3e106_ev lin3e84_seq lin3e91_sweep lin3e72_join lin3e70_step lin3e96_ind lin3e101_hand lin3e109_cst lin3e15_psi lin3s7_blk lin3e112_gap lin3e112_eb.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  assert (Eq : Z.of_nat (qE m) = 184 * aL (S m) + 59) by lia.
  pose proof (lin3e17_law.LpN_Z p') as EL. fold (LN_ p') in EL.
  replace (S p') with (qE m) in EL by lia.
  pose proof (SW_le (qE m)) as HS.
  assert (EaS : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  pose proof (pow4_lin (qE m - 10)) as PL.
  assert (E4 : 4 ^ Z.of_nat (qE m) = 1048576 * 4 ^ Z.of_nat (qE m - 10)).
  { replace (Z.of_nat (qE m)) with (10 + Z.of_nat (qE m - 10)) by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  assert (ES : 4 ^ Z.of_nat (S (qE m)) = 4 * 4 ^ Z.of_nat (qE m)) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
  assert (EQ : 16 * 16 ^ Z.of_nat p' = 4 ^ Z.of_nat (qE m) * 4 ^ Z.of_nat (qE m)).
  { rewrite <- Z.pow_add_r by lia. change 16 with (4 ^ 2) at 2. rewrite <- Z.pow_mul_r by lia.
    change 16 with (4 ^ 2). rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  unfold thrS, cFS. rewrite (tAS_oddm m Em). fold p'. rewrite EaS, ES.
  set (w := 4 ^ Z.of_nat (qE m)) in *. set (w0 := 4 ^ Z.of_nat (qE m - 10)) in *.
  assert (W2 : 1048576 * w <= w * w) by (apply Z.mul_le_mono_nonneg_r; lia).
  set (ww := w * w) in *. set (Qq := 16 ^ Z.of_nat p') in *.
  set (ev := EvEK p' (lin3e23_end.x0N (S (S m) + 2))) in *. set (Lam := LamL m Fb1) in *. set (tA := tAzE (seqL m)) in *.
  set (sw := lin3d14_kappa.SW (qE m)) in *. set (a := aL (S m)) in *. set (Ln := LN_ p') in *.
  clearbody ww Qq ev Lam tA sw a Ln w0. lia.
Qed.
