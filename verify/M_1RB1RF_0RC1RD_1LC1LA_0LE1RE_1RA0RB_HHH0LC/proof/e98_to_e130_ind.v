(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c0_to_c0_closure d26_to_e65_const d31_to_e16_pi e17_to_f74_low e19_to_e21_chk e22_to_e122_dig e22_to_e55_even e25_to_e74_c0
 e26_to_e485_digits e27_to_e28_merge e29_to_e67_alg e36_to_e78_old e48_to_e88_norm e54_to_e121_law e55_to_e63_step e56_to_e57_ev e72_to_e76_stop
 e77_to_perf_ta e83_to_e89_tokj m1_to_m2_reent.
From L3 Require lin3e76_inst lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e98_inst.
Import lin3e65_const lin3e65_lock lin3e55_off lin3e23_seq lin3e22_val3 lin3e56_memo lin3e63_step lin3e55_chk lin3e76_num lin3e76_stop lin3e36_res
 lin3e29_chain lin3e71_step lin3e23_val3 lin3e56_k4 lin3e54_e3end lin3e76_inst lin3e69_inst lin3e95_even lin3e95_wake lin3e51_vseg lin3e51_wakef.
Local Notation F4 := (FbQ 978 c_e3 K_e3 4 gA_e3 gB_e3 0 Fb_e3 486).
Definition VO (m0 : nat) (l : Lv) (Fb0 : N) : Z :=
  16 * absIseg 0 (2 * lp l + 3) (Iw (lp l) (YsZ (lp l) (KfL (lp l)) (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)))
     (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l))) (GK (m0 + 2) (kOf l - 1))) + 16.
Definition VE (m0 : nat) (l : Lv) (Fb : N) : Z :=
  16 * absIseg 0 (2 * lp l + 3) (Iw (lp l) (YF (S (S (lp l))) (lp l) (G1F (lp l) (ost2 (oE l Fb))) (Fb2F (lp l) (ost3 (oE l Fb))))
     (GK (m0 + 2) (kOf l))) + 16.
Definition VEn (m0 p k : nat) : Z :=
  16 * absIseg 0 (2 * p + 3) (4 * ((61440 * (4 ^ Z.of_nat (p - 1) * 4 ^ Z.of_nat (p - 1)) - 171048960 * (4 ^ Z.of_nat (p - 1) * 16 ^ Z.of_nat (k - 1)) -
     1382400 * (4 ^ Z.of_nat (p - 1) * aL m0) - 448800 * 4 ^ Z.of_nat (p - 1) - 1069056 * 16 ^ Z.of_nat (k - 1) - 6720 * aL m0 - 2184) / 15) +
     6 * Z.of_N (GK (m0 + 2) k) + 36 * Z.of_nat p + 118 - 2 * 4 ^ Z.of_nat (2 * p + 4)) + 16.
Theorem VE_num m0 l Fb : (2 <= m0)%nat -> Nat.even m0 = true -> RealL m0 l -> FbReal m0 l Fb -> VE m0 l Fb = VEn m0 (lp l) (kOf l).
Proof.
  intros Hm He HR HF. unfold VE, VEn, Iw. pose proof (Yeven_val m0 l Hm He HR Fb HF) as Y15.
  set (Y := YF _ _ _ _) in *. rewrite <- Y15, (Z.mul_comm 15 Y), Z.div_mul by lia. reflexivity.
Qed.
Lemma HF4 : FbReal 2 lv4 F4.
Proof.
  assert (Hk : (0 < kOf lv4)%nat) by (rewrite kOf4; lia).
  pose proof (FbK_real 2 lv4 (le_n 2) eq_refl real4r 0 Hk Fb_e3) as HF.
  destruct f4 as (E1 & E2 & E3 & E4 & _). rewrite Nat.sub_0_r, kOf4, E1, E2, E3, E4, K4 in HF. change (2 + 2)%nat with 4%nat in HF. exact HF.
Qed.
Definition I4 : Z := VE 2 lv4 F4 - Z.of_N (z3_g2 - bneed 1959).
End lin3e98_inst.

Module lin3e109_cst.
Import lin3t_round lin3b1_jump lin3e16_child lin3e21_chk lin3r13_psi lin3e35_kap lin3e35_hcr lin3e36_res lin3e21_res lin3e36_resK lin3e83_law
 lin3e35_cst Znumtheory Zpow_facts lin3e95_end.
Local Open Scope Z_scope.
Section C.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : fitsK ka nn.
Notation P0 := (P0K ka).
Notation rho := (rk P0 (dK ka) (G0K ka) nn).
Lemma cells_last : Z.of_nat (cellsF (FE (S P0) tE) rho) = kcK ka.
Proof.
  pose proof Hfit as [H1 _].
  destruct (lin3e21_chk.resB_e19 P0 (ka + 3) (ka + 3) (dK ka) (G0K ka) nn (nn - 1) (kcK ka) (resB_ok ka nn Hk Hfit) (nn - 1) (le_n _))
    as (_ & Ch & _).
  replace (S (nn - 1)) with nn in Ch by lia. destruct Ch as (_ & _ & _ & Ec).
  rewrite <- Ec. unfold lin3e16_child.cE. rewrite <- cellsFN_eq. unfold cellsFN. cbn [phiFN fst snd tlen tc length].
  rewrite Nat.add_0_r. reflexivity.
Qed.
Lemma cells_zero : Z.of_nat (cellsF (FE (S P0) tE) 0) = 7 * Z.of_nat P0 + 19.
Proof.
  pose proof (psiE_K ka Hk) as E. unfold lin3r13_psi.psi in E. change 0%N with (N.of_nat 0) in E. rewrite cellsFN_eq in E. lia.
Qed.
Lemma kc_le : kcK ka <= 7 * Z.of_nat P0 + 15.
Proof. unfold kcK. destruct (Nat.odd ka); lia. Qed.
Theorem used_last :
  Z.of_nat (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0)) = 3 * Z.of_nat rho + 7 * Z.of_nat P0 + 19 - kcK ka.
Proof.
  rewrite (cOv_K ka Hk), Nat.add_0_r. unfold usedF. rewrite Nat.sub_diag.
  pose proof cells_last. pose proof cells_zero. pose proof kc_le. lia.
Qed.
Theorem used_last_GK :
  Z.of_nat (4 + (usedF (FE (S P0) tE) rho rho + lin3m2_ahalf.cOv (S P0))) = 2 * Z.of_N (GK ka (i0K ka + nn)) + 9 * Z.of_nat P0 + 25.
Proof.
  pose proof used_last as U. destruct (last_chunk_nums ka nn Hk Hfit) as [E _]. cbv zeta in E. lia.
Qed.
End C.
Definition gOf (ka nn : nat) : Z := tok1 ka (i0K ka + (nn - 2)) - 2 * Z.of_N (GK ka (i0K ka + nn)) - 9 * Z.of_nat (P0K ka) - 27.
Definition hOf (ka nn : nat) : Z := tokJ ka (i0K ka + (nn - 2)) 2 - 2.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ.
Lemma room_gOf ka nn : (3 <= ka)%nat -> fitsK ka nn -> 0 <= gOf ka nn ->
  tok1 ka (i0K ka + (nn - 2)) - 2 =
  Z.of_nat (4 + (usedF (FE (S (P0K ka)) tE) (rk (P0K ka) (dK ka) (G0K ka) nn) (rk (P0K ka) (dK ka) (G0K ka) nn) + lin3m2_ahalf.cOv (S (P0K ka)) + Z.to_nat (gOf ka nn))).
Proof.
  intros Hk Hfit Hg. pose proof (used_last_GK ka nn Hk Hfit) as U. unfold gOf in *. lia.
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN lin3e20_zone.Pnx
 lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ.
End lin3e109_cst.

Module lin3e130_ind.
Import Znumtheory Zpow_facts lin3e98_inst lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind lin3e36_res lin3e51_wakef lin3e109_cst lin3e93_sweep.
Local Open Scope Z_scope.
Definition sEA (m : nat) (Fb0 : N) : sst :=
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let V := VO m0 l Fb0 in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  (K1, [], S q, 4 * I + 28 - h).
End lin3e130_ind.
