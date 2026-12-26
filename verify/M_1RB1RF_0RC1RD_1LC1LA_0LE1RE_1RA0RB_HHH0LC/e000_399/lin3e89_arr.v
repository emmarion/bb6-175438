From L3 Require lin3m3_child lin3s11_train.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3r20_round lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e16_child lin3e19_land lin3e19_can lin3e21_res lin3e21_chk lin3e21_reg lin3e22_climb lin3e35_kap lin3e35_cst lin3e35_hcr lin3e36_deb lin3e36_ar lin3e36_res lin3e36_resK lin3e89_dig lin3e89_cert.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition gZ (ka a : nat) : Z := Z.of_N (GK ka (i0K ka + a)).
Definition dZK (ka : nat) : Z := Z.of_N (dK ka).
Definition pZ (ka : nat) : Z := Z.of_nat (P0K ka).
Definition wZ (ka : nat) : Z := Z.of_N (WK ka).
Definition fZ (ka : nat) : Z := 4 * (wZ ka * wZ ka).
Definition KzK (ka a : nat) : Z := 29 * gZ ka a + 2 * dZK ka - 3 * pZ ka - 11.
Lemma fZ_pow ka : (3 <= ka)%nat -> fZ ka = 4 ^ Z.of_nat (P0K ka + 2).
Proof.
  intro Hk. unfold fZ, wZ. rewrite <- N2Z.inj_mul, <- (W_sq ka Hk), p4_Zr.
  replace (P0K ka + 2)%nat with (S (PbK ka)) by (unfold PbK; lia). rewrite pow4_SZ. reflexivity.
Qed.
Lemma pair_facts ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in let kc := kcK ka in
  3 * Z.of_nat (rk P d G0 a) = 2 * gZ ka a + kc + 2 * pZ ka + 2 /\
  3 * Z.of_nat (rk P d G0 (S a)) = 2 * (16 * gZ ka a + dZK ka) + kc + 2 * pZ ka + 2 /\
  2 * Z.of_nat (nk P d G0 a) = 3 * Z.of_nat (rk P d G0 a) - kpZ P kc /\
  2 * Z.of_nat (nk P d G0 (S a)) = 3 * Z.of_nat (rk P d G0 (S a)) - kpZ P kc /\
  cE (S P) (N.of_nat (rk P d G0 (S a))) = kc /\
  30 * KzK ka a + 13 <= 28 * (wZ ka * wZ ka) /\
  exists ct sf inc hf u,
    lin3m3_child.childChk P (N.of_nat (rk P d G0 (S a))) (N.of_nat (3 * rk P d G0 a + nk P d G0 a + 2)) ct =
      Some ((2 * P + 3)%nat, sf, 4%nat, inc, 4%nat) /\ (sf <= 2 * LpN (2 * P + 3))%N /\
    NF u /\ OSt (2 * P + 3) hf (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros Hk Hfit Ha P d G0 kc.
  pose proof (resB_ok ka nn Hk Hfit) as HB. fold P d G0 kc in HB.
  destruct (resB_parts _ _ _ _ _ _ _ _ HB) as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & Hm & _ & Hq0 & Hq5 & HwB).
  assert (Ha1 : (a <= nn - 1)%nat) by lia.
  destruct (resB_e19 _ _ _ _ _ _ _ _ HB a Ha1) as (C1 & C2 & Eo & Q0 & Q5 & HWn & _).
  pose proof (res_rho P _ d G0 nn kc HP HC HG0 Hdiv Hmax Hlt Hwin a ltac:(lia) (regB_Reg _ _ _ _ _ _ _ _ HB a ltac:(lia))) as R1.
  pose proof (res_rho P _ d G0 nn kc HP HC HG0 Hdiv Hmax Hlt Hwin (S a) ltac:(lia) (regB_Reg _ _ _ _ _ _ _ _ HB (S a) ltac:(lia))) as R2.
  pose proof (V0_K ka Hk) as EV. fold P in EV. rewrite EV in R1, R2.
  assert (Eg : forall k, gk d G0 k = GK ka (i0K ka + k)) by (intro k; unfold d, G0, G0K; apply (gk_GK ka Hk)).
  assert (EgS : Z.of_N (gk d G0 (S a)) = 16 * gZ ka a + dZK ka).
  { cbn [gk]. rewrite N2Z.inj_add, N2Z.inj_mul, Eg. reflexivity. }
  rewrite EgS in R2. rewrite Eg in R1. fold (gZ ka a) in R1. change (pZ ka) with (Z.of_nat P).
  split; [lia|]. split; [lia|].
  destruct C1 as (_ & _ & En1 & _). destruct C2 as (X1 & X2 & En2 & Ec2).
  split; [exact En1|]. split; [exact En2|]. split; [exact Ec2|].
  split.
  -
    pose proof (Qh_mono P _ d G0 nn kc HP HC HG0 Hdiv Hmax Hlt Hwin (S a) (nn - 1) ltac:(lia)) as QM.
    unfold Qh in QM, Hq5. rewrite EgS in QM.
    pose proof (CzZ ka Hk) as ECz. fold P in ECz. rewrite ECz in QM, Hq5. unfold Czz in *.
    pose proof (WWZ ka Hk) as EWW. fold P in EWW. rewrite EWW in QM, Hq5.
    pose proof (dZ ka Hk) as Ed. unfold dz in Ed. fold d in Ed.
    pose proof (lZ ka Hk) as Hl. pose proof (WuZ ka Hk) as HWu.
    unfold KzK, pZ, dZK, wZ. change (P0K ka) with P. change (dK ka) with d.
    assert (EPz : Z.of_nat P = 23 * Z.of_N (lK ka) + 4) by (unfold P, P0K; lia).
    assert (HW : 16 * (3 * Z.of_N (lK ka) + 1) <= Z.of_N (WK ka)).
    { pose proof (W_sz ka Hk 0 ltac:(destruct Hfit as [_ F]; unfold i0K in F; lia)) as S0.
      change (16 ^ N.of_nat 0)%N with 1%N in S0. pose proof (uZ ka Hk) as Eu. lia. }
    set (w := Z.of_N (WK ka)) in *. set (l := Z.of_N (lK ka)) in *. set (g := gZ ka a) in *.
    set (gm := Z.of_N (gk d G0 (nn - 1))) in *.
    assert (Hg0 : 0 <= g) by (unfold g, gZ; lia).
    assert (Hw2 : 1000 * w <= w * w) by (apply Z.mul_le_mono_nonneg_r; lia).
    change (dZK ka) with (Z.of_N d) in QM. clear - QM Hq5 Ed Hl HW Hg0 Hw2 EPz. lia.
  - assert (HP2 : (2 <= P)%nat) by (pose proof (P0_ge ka Hk); unfold P; lia).
    destruct (e19_certS P (c1Z P d kc) (kpZ P kc) kc _ _ _ _ _ _ _ _ HP2 (debB_K ka Hk)
                (conj (proj1 (proj1 (resB_e19 _ _ _ _ _ _ _ _ HB a Ha1))) (proj2 (proj1 (resB_e19 _ _ _ _ _ _ _ _ HB a Ha1))))
                (conj X1 (conj X2 (conj En2 Ec2))) Eo Q0 Q5 HWn) as (ct & sf & inc & Hc & Hsf & hf & u & Hu & HO).
    pose proof (debc_K ka Hk) as Edb. fold P in Edb. rewrite Edb in Hc. exists ct, sf, inc, hf, u. split; [exact Hc|]. split; [exact Hsf|]. split; [exact Hu | exact HO].
Qed.
Definition sA45 (ka a : nat) : Z := 22 * (fZ ka * fZ ka) - 30 * (fZ ka * KzK ka a) + 75 * pZ ka + 8 + 15 * eXK ka.
Definition nA3 (ka a : nat) : Z := 57 * gZ ka a + 3 * dZK ka + 2 * fZ ka + 21 * pZ ka + 103 - 3 * eXK ka.
Definition qK (ka : nat) : nat := N.to_nat (46 * LpN (ka - 2) + 11).
Lemma P_qK ka : (3 <= ka)%nat -> P0K ka = (2 * qK ka + 5)%nat.
Proof. intro Hk. unfold P0K, qK, lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S. lia. Qed.
Lemma nq_P ka : (3 <= ka)%nat -> 2 * Z.of_nat (nK ka) + Z.of_nat (qK ka) = pZ ka - 2.
Proof. intro Hk. unfold pZ. rewrite (P_qK ka Hk). unfold nK, qK. lia. Qed.
Lemma fZ_ge ka : (3 <= ka)%nat -> 16 <= fZ ka.
Proof.
  intro Hk. rewrite (fZ_pow ka Hk), Nat2Z.inj_add, Z.pow_add_r by lia.
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (P0K ka)) ltac:(lia) ltac:(lia)). change (4 ^ Z.of_nat 2) with 16. lia.
Qed.
Lemma W2_q ka : (3 <= ka)%nat -> wZ ka * wZ ka = 4096 * (15 * Z.of_N (Pat 1 (qK ka)) + 1).
Proof.
  intro Hk. unfold wZ. rewrite <- N2Z.inj_mul, <- (W_sq ka Hk). unfold PbK. rewrite (P_qK ka Hk).
  replace (S (2 * qK ka + 5)) with (6 + 2 * qK ka)%nat by lia. rewrite p4_add, <- pow16_4, p16_Pat. change (p4 6) with 4096%N. lia.
Qed.
Lemma ar_hv F K g dd p kc rka rkS nka psiO tw hv :
  3 * rka = 2 * g + kc + 2 * p + 2 -> 3 * rkS = 2 * (16 * g + dd) + kc + 2 * p + 2 ->
  2 * nka = 3 * rka - (3 * kc - 12 * (p + 1) - 28) -> K = 29 * g + 2 * dd - 3 * p - 11 ->
  15 * psiO = 22 * F ^ 2 - 120 * (p + 3) * (F + 1) - 127 - 30 * F * (3 * rkS - kc - (3 * rka + nka + 2)) - 15 * (4 - 4) ->
  psiO = tw - 4 * 1 + hv - (4 * (2 * p + 3) + 9) ->
  15 * (tw + hv) = 22 * (F * F) - 30 * (F * K) - 112.
Proof.
  intros R1 R2 N1 EK V1 Hpsi.
  assert (E : 3 * rkS - kc - (3 * rka + nka + 2) = K - 4 * p - 12) by lia.
  rewrite E in V1. subst psiO. clear - V1.
  replace (22 * F ^ 2 - 120 * (p + 3) * (F + 1) - 127 - 30 * F * (K - 4 * p - 12) - 15 * (4 - 4))
    with (22 * (F * F) - 30 * (F * K) - 120 * p - 487) in V1 by ring. lia.
Qed.
Lemma ar_psi F K g dd p kc rka rkS nka psiO :
  3 * rka = 2 * g + kc + 2 * p + 2 -> 3 * rkS = 2 * (16 * g + dd) + kc + 2 * p + 2 ->
  2 * nka = 3 * rka - (3 * kc - 12 * (p + 1) - 28) -> K = 29 * g + 2 * dd - 3 * p - 11 ->
  15 * psiO = 22 * F ^ 2 - 120 * (p + 3) * (F + 1) - 127 - 30 * F * (3 * rkS - kc - (3 * rka + nka + 2)) - 15 * (4 - 4) ->
  15 * psiO = 22 * (F * F) - 30 * (F * K) - 120 * p - 487.
Proof.
  intros R1 R2 N1 EK V1.
  assert (E : 3 * rkS - kc - (3 * rka + nka + 2) = K - 4 * p - 12) by lia.
  rewrite E in V1. rewrite V1. ring.
Qed.
Lemma ar_h0 F K tw ww : 30 * K + 13 <= 28 * ww -> F = 4 * ww -> 16 <= F -> tw + 4 <= F * F ->
  15 * (tw + 0) = 22 * (F * F) - 30 * (F * K) - 112 -> False.
Proof.
  intros HB EF HF TB E.
  assert (HFK : F * (30 * K + 13) <= F * (7 * F)) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (F * (30 * K + 13)) with (30 * (F * K) + 13 * F) in HFK by ring. replace (F * (7 * F)) with (7 * (F * F)) in HFK by ring.
  lia.
Qed.
Lemma ar_fin F K g dd p kc rka rkS nka nkS psiO tw sf sdu inc cO eX :
  3 * rka = 2 * g + kc + 2 * p + 2 -> 3 * rkS = 2 * (16 * g + dd) + kc + 2 * p + 2 ->
  2 * nka = 3 * rka - (3 * kc - 12 * (p + 1) - 28) -> 2 * nkS = 3 * rkS - (3 * kc - 12 * (p + 1) - 28) ->
  15 * (tw + F * F) = 22 * (F * F) - 30 * (F * K) - 112 ->
  psiO = tw - 4 * 1 + F * F - (4 * (2 * p + 3) + 9) -> psiO = 3 * sf - cO ->
  3 * sf = tw + sdu + F * F + 12 -> sdu = 3 * (2 * p - 2) + (eX - (p - 2)) ->
  3 * (inc + cO) = 3 * kc + 3 * (3 * rka + nka + 2) + 2 * F + 12 * p + 43 + 3 * 4 ->
  45 * sf = 22 * (F * F) - 30 * (F * K) + 75 * p + 8 + 15 * eX /\
  3 * (inc + 3 + nkS) = 57 * g + 3 * dd + 2 * F + 21 * p + 103 - 3 * eX.
Proof. intros. split; lia. Qed.
Theorem arr_cert ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in
  exists ct sf inc,
    lin3m3_child.childChk P (N.of_nat (rk P d G0 (S a))) (N.of_nat (3 * rk P d G0 a + nk P d G0 a + 2)) ct =
      Some ((2 * P + 3)%nat, sf, 4%nat, inc, 4%nat) /\ (sf <= 2 * LpN (2 * P + 3))%N /\
    45 * Z.of_N sf = sA45 ka a /\
    3 * (Z.of_N inc + 3 + Z.of_nat (nk P d G0 (S a))) = nA3 ka a /\
    15 * psi (FO (2 * P + 3) tE) sf = 22 * (fZ ka * fZ ka) - 30 * (fZ ka * KzK ka a) - 120 * pZ ka - 487.
Proof.
  intros Hk Hfit Ha P d G0.
  destruct (pair_facts ka nn a Hk Hfit Ha) as (R1 & R2 & N1 & N2 & Ec & HB & ct & sf & inc & hf & u & Hc & Hsf & Hu & HO).
  fold P d G0 in R1, R2, N1, N2, Ec, Hc, Hsf, HO.
  exists ct, sf, inc. split; [exact Hc|]. split; [exact Hsf|].
  destruct (child_value _ _ _ _ _ _ _ _ _ Hc Hsf) as (_ & V1 & V2).
  destruct (OSt_facts _ _ _ _ HO) as (_ & _ & _ & _ & _ & _ & Hpsi).
  destruct HO as (Hh & Hok & Hfz & Hlen & _ & _ & Es).
  rewrite psiE_cells, Ec in V1. rewrite Ec in V2.
  pose proof (psiO_cells (2 * P + 3) sf) as EcO.
  set (w := u ++ [pC; pA; pC; pA; pDp]) in *.
  assert (Enf : nfrz w = 1%N) by (unfold w; rewrite nfrz_app, (nfrz_NF u Hu); reflexivity).
  assert (ETv : Tv w = (1024 * Tv u + 1904)%N) by (unfold w; rewrite Tv_app; reflexivity).
  assert (EsD : sD w = (sD u + 10)%N) by (unfold w; rewrite sD_app; reflexivity).
  assert (Elu : length u = (2 * P - 2)%nat) by (unfold w in Hlen; rewrite length_app in Hlen; cbn [length] in Hlen; clear - Hlen; lia).
  pose proof (T_rel w) as TR. pose proof (Tv_bnd w) as TB. rewrite Hlen in TB.
  pose proof (fZ_pow ka Hk) as EF. fold P in EF. unfold FF in V1, V2. rewrite <- EF in V1, V2.
  assert (EFF : Z.of_N (4 ^ N.of_nat (S (2 * P + 3))) = fZ ka * fZ ka).
  { rewrite EF, <- Z.pow_add_r by (clear; lia). rewrite p4_Zr. f_equal. clear. lia. }
  pose proof (LpN_q (2 * P + 3)) as ELq.
  rewrite Enf in Hpsi. unfold hvO in Hpsi. unfold offO, lin3r20_jumpc.offR in Es. cbn [isOdd levF] in Es.
  set (kc := kcK ka) in *. unfold kpZ in N1, N2.
  assert (EgbZ : Z.of_N (N.of_nat (3 * rk P d G0 a + nk P d G0 a + 2)) =
                 3 * Z.of_nat (rk P d G0 a) + Z.of_nat (nk P d G0 a) + 2) by (clear; lia).
  rewrite EgbZ in V1, V2. rewrite nat_N_Z in V1.
  assert (EP' : Z.of_nat (2 * P + 3) = 2 * pZ ka + 3) by (unfold pZ; fold P; clear; lia).
  assert (EPz : Z.of_nat P = pZ ka) by reflexivity.
  assert (EPS : Z.of_nat (S P) = pZ ka + 1) by (unfold pZ; fold P; clear; lia).
  assert (EP2 : Z.of_nat (2 * P - 2) = 2 * pZ ka - 2) by (unfold pZ; fold P; pose proof (P_qK ka Hk) as EE; fold P in EE; clear - EE; lia).
  rewrite EPS in N1, N2. rewrite EPz in V1. rewrite EP' in Hpsi. rewrite EPz in V2.
  change (Z.of_nat 4) with 4 in V1, V2. change (Z.of_N 1) with 1 in Hpsi.
  set (F := fZ ka) in *. set (K := KzK ka a) in *.
  assert (EK : K = 29 * gZ ka a + 2 * dZK ka - 3 * pZ ka - 11) by reflexivity.
  pose proof (ar_hv _ _ _ _ _ _ _ _ _ _ _ _ R1 R2 N1 EK V1 Hpsi) as Ehv.
  pose proof (ar_psi _ _ _ _ _ _ _ _ _ _ R1 R2 N1 EK V1) as Epsi.
  assert (Eh0 : hf = 0%N).
  { destruct Hh as [E0|E1]; [exact E0|exfalso]. rewrite E1 in Ehv. change ((1 - 1) * _)%N with 0%N in Ehv. change (Z.of_N 0) with 0 in Ehv.
    assert (T2 : Z.of_N (Tv w) + 4 <= F * F) by (rewrite <- EFF; clear - TB; lia).
    exact (ar_h0 F K _ (wZ ka * wZ ka) HB eq_refl (fZ_ge ka Hk) T2 Ehv). }
  rewrite Eh0 in Ehv, Es, Hpsi. change (0 =? 1)%N with false in Es. cbv iota in Es.
  change (1 - 0)%N with 1%N in Ehv, Hpsi. rewrite N.mul_1_l, EFF in Ehv, Hpsi.
  set (q := qK ka). set (oq := Z.of_N (Pat 1 q)).
  pose proof (W2_q ka Hk) as EW2. fold q oq in EW2.
  assert (EFq : F = 16384 * (15 * oq + 1)) by (unfold F, fZ; rewrite EW2; ring).
  set (Xz := 28 * (4096 * oq + 273) + 1 - 2 * K).
  assert (E15X : 15 * Xz + 30 * K + 13 = 28 * (wZ ka * wZ ka)) by (unfold Xz; rewrite EW2; ring).
  assert (HX0 : 0 <= Xz) by (clear - E15X HB; lia).
  pose proof (excX ka nn a (Z.to_N Xz) Hk Hfit Ha) as EX. rewrite Z2N.id in EX by exact HX0.
  specialize (EX E15X). set (X := Z.to_N Xz) in *.
  assert (ETu : Tv u = (((X * 4 ^ N.of_nat 1 + 3) * 16 ^ N.of_nat q + Pat 7 q) * 4 ^ N.of_nat 1 + 0)%N).
  { apply N2Z.inj. apply (Z.mul_reg_l _ _ 15360 ltac:(clear; lia)).
    rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul, N2Z.inj_add, N2Z.inj_mul.
    rewrite p16_Pat, (Pat_mul 7 q). rewrite !N2Z.inj_add, !N2Z.inj_mul. fold oq.
    unfold X. rewrite Z2N.id by exact HX0. change (Z.of_N (4 ^ N.of_nat 1)) with 4.
    change (Z.of_N 0) with 0. change (Z.of_N 3) with 3. change (Z.of_N 7) with 7. change (Z.of_N 15) with 15. change (Z.of_N 1) with 1.
    assert (E1 : 15360 * Z.of_N (Tv u) = 7 * (F * F) - 30 * (F * K) - 28672) by (clear - Ehv ETv; lia).
    rewrite E1, EFq. unfold Xz. ring. }
  assert (Exu : exc (Tv u) = eXK ka - 2 * Z.of_nat (nK ka) - Z.of_nat q).
  { rewrite ETu. rewrite exc_add by (vm_compute; reflexivity).
    rewrite exc_16 by (apply Pat_lt; clear; lia). rewrite exc_add by (vm_compute; reflexivity).
    rewrite EX, (exc_Pat 7 q ltac:(clear; lia) eq_refl). change (exc 3) with 0. change (exc 0) with 0. ring. }
  assert (EsDu : Z.of_N (sD u) = 3 * Z.of_nat (2 * P - 2) + exc (Tv u)).
  { pose proof (lowW_eq (2 * P - 2) [] u Hu Elu) as EL. cbn [app] in EL.
    assert (P2 : (2 * P - 2 = S (2 * P - 3))%nat) by (pose proof (P_qK ka Hk) as EE; fold P in EE; clear - EE; lia).
    rewrite <- EL at 1. rewrite P2, lin3s11_train.sD_lowW.
    pose proof (sdV_exc (2 * P - 3) (Tv u) (Tv_mod4 u)) as SE. unfold sdV in SE.
    rewrite lin3s11_train.sumLo_eq, N.add_0_l in SE. apply SE.
    pose proof (Tv_bnd u) as TBu. rewrite Elu, P2 in TBu.
    rewrite (Nat2N.inj_succ (S (2 * P - 3))), N.pow_succ_r' in TBu. clear - TBu. lia. }
  pose proof (nq_P ka Hk) as Enq. fold q in Enq.
  assert (E3s : 3 * Z.of_N sf = Z.of_N (Tv w) + Z.of_N (sD u) + F * F + 12) by (clear - Es TR EsD ELq EFF; lia).
  assert (Esdu : Z.of_N (sD u) = 3 * (2 * pZ ka - 2) + (eXK ka - (pZ ka - 2))) by (clear - EsDu Exu Enq EP2; lia).
  rewrite EcO in Hpsi.
  unfold sA45, nA3. fold F K.
  assert (Fin := ar_fin F K _ _ _ kc _ _ _ _ _ _ _ _ _ (cO (2 * P + 3) sf) _ R1 R2 N1 N2 Ehv Hpsi eq_refl E3s Esdu V2).
  destruct Fin as [F1 F2]. split; [exact F1|]. split; [exact F2 | exact Epsi].
Qed.
Lemma chunk_top ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  let P := P0K ka in let d := dK ka in let G0 := G0K ka in
  cE (S P) (N.of_nat (rk P d G0 a)) = kcK ka /\ (rk P d G0 a < Lp (S P))%nat.
Proof.
  intros Hk Hfit Ha P d G0.
  pose proof (resB_ok ka nn Hk Hfit) as HB. fold P d G0 in HB.
  destruct (resB_e19 _ _ _ _ _ _ _ _ HB a ltac:(lia)) as ((_ & Hr & _ & Ec) & _). split; [exact Ec | exact Hr].
Qed.
