From L3 Require lin3b1_jump lin3c1_entry lin3d18_late lin3e0_fastphi lin3e105_skel lin3e111_marg lin3e123_tg lin3e126_foldz lin3e136_gap lin3e17_any lin3e51_wakef lin3e82_word lin3e93_sweep lin3k_phi lin3w58_desc lin3w58_life lin3w58_tight.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e0_fastphi lin3e51_wakef lin3e105_skel lin3e111_marg lin3e123_tg lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 BQ.
From L3 Require Import lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 BQ lin3e107_sweep.vfrzX vmk vend.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e131_foldw.vfrzW lin3e131_foldw.frz1F.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque p4 vtrain BQ.
Local Transparent vtrain.
From L3 Require Import lin3e111_marg lin3e123_tg lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
From L3 Require Import lin3e82_word lin3e126_foldz lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e131_foldw.vfrzW.
From Coq Require Import Bool.
From L3 Require Import lin3b1_jump lin3k_phi lin3c1_entry lin3w58_life lin3w58_desc lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque BQ p4 vmk vtrain vend.
From L3 Require Import lin3w58_tight lin3e93_sweep.
Lemma Ew_m4 w : (lin3e17_any.Ew w mod 4 = 0)%Z.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [lin3e17_any.Ew].
  rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  set (a := (4 ^ Z.of_nat (length w))%Z). set (b := lin3e17_any.edg x). set (c := lin3e17_any.Ew w) in *. clearbody a b c.
  replace (b * (4 * a) + c)%Z with (c + b * a * 4)%Z by ring. rewrite Z.mod_add by lia. exact IH.
Qed.
Lemma fzcl_form p : 1 <= p -> exists w, (Z.of_nat (fzcl p) = 4 * Z.of_nat p + 3 * Z.of_nat (Lp p) + 5 - lin3e17_any.Ew w)%Z /\
  6 * p + 11 <= fzcl p <= 9 * p + 11.
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5. exists (blk p (Lp p - 2)). rewrite lin3e51_wakef.fzcl_eq, fzr_eq.
  assert (E0 : enc (phiO p (2 * Lp p - 1)) = regP [0] (blk p (Lp p - 2))).
  { unfold phiO. replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia. reflexivity. }
  rewrite E0. pose proof (rl_regP [0] (blk p (Lp p - 2)) eq_refl) as C0. rewrite blk_len in C0. cbn [hc] in C0. rewrite C0.
  pose proof (ew_blk p (Lp p - 2) ltac:(lia)) as W0.
  pose proof (cellsW_ub (blk p (Lp p - 2))) as U. rewrite blk_len in U. lia.
Qed.
Theorem fzcl_m4 p : 1 <= p -> exists k, fzcl p = 4 * k /\ 6 * p + 11 <= 4 * k <= 9 * p + 11.
Proof.
  intro Hp. destruct (fzcl_form p Hp) as (w & E & B). pose proof (Ew_m4 w) as M. destruct (Lp_mod4 p Hp) as (a & Ea).
  pose proof (Z.div_mod (lin3e17_any.Ew w) 4 ltac:(lia)) as D. rewrite M in D. exists (Z.to_nat (Z.of_nat p + 3 * Z.of_nat a + 2 - lin3e17_any.Ew w / 4)). lia.
Qed.
Lemma tightE_eq P (g : nat) : 1 <= P -> (32 * p4 (2 * P) + 60 * Z.of_nat P <= Z.of_nat g)%Z ->
  exists k, fzcl (2 * P + 2) = 4 * k /\ 12 * P + 23 <= 4 * k <= 18 * P + 29 /\
  (Z.of_N (tightE (2 * P + 2) (N.of_nat g)) = Z.of_nat g - 32 * p4 (2 * P) - 8 * Z.of_nat P - 20 + 4 * Z.of_nat k)%Z /\
  (bneedG (2 * P + 2) <= N.of_nat g + 8 * LpN (2 * P))%N.
Proof.
  intros HP HG. destruct (fzcl_m4 (2 * P + 2) ltac:(lia)) as (k & Ek & Bk). exists k. split; [exact Ek|]. split; [lia|].
  assert (E1 : (p4 (S (2 * P)) = 3 * Z.of_nat (Lp (2 * P)) + 1)%Z) by apply lin3e136_gap.p4_Lp.
  rewrite lin3e105_skel.p4S' in E1.
  assert (E2 : Lp (2 * P + 1) = 4 * Lp (2 * P) + 1) by (replace (2 * P + 1) with (S (2 * P)) by lia; reflexivity).
  pose proof (LpN_eq (2 * P)) as L0. pose proof (LpN_eq (2 * P + 1)) as L1.
  unfold tightE, bneedG. rewrite lin3e0_fastphi.LpF_eq, Ek.
  replace (2 * P + 2 - 2) with (2 * P) by lia. replace (2 * P + 2 - 1) with (2 * P + 1) by lia.
  rewrite L0, L1, E2. pose proof (lin3d18_late.Lp_ge (2 * P)) as LG. generalize dependent (Lp (2 * P)). generalize dependent (p4 (2 * P)). clear -Bk HP. intros. split; lia.
Qed.
Theorem tight_of_rest P g : 64 <= P -> g mod 4 = 3 ->
  ((33 * p4 (2 * P) <= Z.of_nat g <= 36 * p4 (2 * P) - 20 * Z.of_nat P)%Z \/
   (36 * p4 (2 * P) + 20 * Z.of_nat P <= Z.of_nat g <= 40 * p4 (2 * P) - 20 * Z.of_nat P)%Z) ->
  tightB (2 * P + 2) (N.of_nat g) = true.
Proof.
  intros HP M4 HB.
  pose proof (lin3e123_tg.BQ_UU (2 * P) ltac:(lia)) as V. pose proof (lin3e123_tg.BQ_ge (2 * P)) as V1.
  unfold lin3e123_tg.UU in V. change (2 ^ 32)%Z with 4294967296%Z in V.
  assert (PL : (Z.of_nat (polyL (2 * P)) + 24 * Z.of_nat P <= BQ (2 * P))%Z).
  { Local Transparent BQ. unfold polyL, BQ. cbv zeta. pose proof (mf_Z (2 * P)) as Em. polys (2 * P). lia. }
  Local Opaque BQ.
  destruct (tightE_eq P g ltac:(lia) ltac:(lia)) as (k & Ek & Bk & Ee & Bn).
  assert (E1 : (p4 (S (2 * P)) = 3 * Z.of_nat (Lp (2 * P)) + 1)%Z) by apply lin3e136_gap.p4_Lp.
  rewrite lin3e105_skel.p4S' in E1. pose proof (LpN_eq (2 * P)) as L0.
  assert (P4m : exists c, p4 (2 * P) = (4 * c)%Z).
  { exists (p4 (2 * P - 1)). rewrite <- lin3e105_skel.p4S'. f_equal. lia. }
  destruct P4m as (c & Ec).
  assert (R3 : (tightE (2 * P + 2) (N.of_nat g) mod 4 = 3)%N).
  { apply N2Z.inj. rewrite N2Z.inj_mod, Ee, Ec. pose proof (Nat.div_mod_eq g 4) as D. rewrite M4 in D.
    replace (Z.of_nat g - 32 * (4 * c) - 8 * Z.of_nat P - 20 + 4 * Z.of_nat k)%Z
      with (3 + (Z.of_nat (g / 4) - 32 * c - 2 * Z.of_nat P - 5 + Z.of_nat k) * 4)%Z by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  unfold tightB. cbv zeta. replace (2 * P + 2 - 2) with (2 * P) by lia. rewrite R3.
  replace (4 <=? 2 * P + 2) with true by (symmetry; apply Nat.leb_le; lia).
  replace (N.leb (bneedG (2 * P + 2)) (N.of_nat g + 8 * LpN (2 * P))) with true by (symmetry; apply N.leb_le; exact Bn).
  generalize dependent (tightE (2 * P + 2) (N.of_nat g)). intros e Ee R3. generalize dependent (polyL (2 * P)). intros pol PL.
  replace (N.leb (N.of_nat pol + 12 * N.of_nat (2 * P)) (2 * e)) with true by (symmetry; apply N.leb_le; lia).
  cbn [andb]. rewrite andb_true_r. apply orb_true_iff. destruct HB as [HB|HB].
  - left. apply N.leb_le. lia.
  - right. apply andb_true_iff. split; apply N.leb_le; lia.
Qed.
