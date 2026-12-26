From L3 Require lin3d25_window lin3e0_fastphi lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e9_inv lin3e11_inv lin3e16_child lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law lin3e28_cert lin3e30_carry.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e503_direct lin3e15_ucls lin3e40_cross lin3e40_lvg lin3e525_pass lin3e525_direct.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section BeforeAlignment.
Variable cl:ucl.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvG cl P h c lam kap lo M ent k0 D0.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := 128 * 4 ^ Z.of_nat P.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Let K := KR P.
Let UKv := lin3d25_window.UoN P + lin3s6_kd.KdC P.
Let OG := OGc q K true.
Let PEv := PEc q K true.
Let MR := MRof P M.
Let HP : (2 <= P)%nat. Proof. exact (proj1 HKc). Qed.
Let Hlo0 : 0 <= lo. Proof. exact (proj1 (proj2 (proj2 (proj2 HKc)))). Qed.
Let Hgap : forall r, lo <= r <= M -> 4100 <= KR P + 4 - 3 * r. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))). Qed.
Let HD : D0 = 2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6).
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))). Qed.
Let Hhbc : psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))). Qed.
Let HD0 : 0 <= D0. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))). Qed.
Let HMb : D0 + 4 * M <= 4 ^ Z.of_nat P.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))))). Qed.
Let HOG : K + UKv + 4104 <= OG.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))). Qed.
Let HKU : 0 <= K + UKv.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))))))). Qed.
Let HUK : 0 <= UKv.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))))). Qed.
Let HL6 : (4096 <= L6)%N.
Proof. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))))))))). Qed.
Let Hcl : ClsOb cl. Proof. exact (proj1 (proj2 (proj2 HKc))). Qed.
Let Hok := proj1 Hcl.
Let Hrun := proj1 (proj2 Hcl).
Let He := proj2 (proj2 Hcl).
Let He4 : (ue cl<=4096)%N. Proof. pose proof He;lia. Qed.
Hypothesis P4 : (4<=P)%nat.
Let B0 := B0of P M.
Theorem var_place X r rs Gx ob z : GI P M (rs, Gx, None, ob) -> tested cl P lo M r rs ->
  let l := newL P r rs in
  let g' := Z.to_N (gz Gx + 4 * last l 0 - K - UKv) in
  AscV P X r (lvOf P (rs, Gx, None, ob) :: z) (Z.to_N X) (lvOf P (l, L6, Some g', ob) :: z) /\
  GI P M (l, L6, Some g', ob).
Proof.
  intros HG HC l g'.
  assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  assert (HGx : K + UKv + 4104 <= Z.of_N Gx).
  { cbn [GI] in HG. destruct ob; [exact HG|]. revert HG. unfold B0, B0of. fold K UKv MR. generalize (MR + 4), K, UKv. clear. intros. lia. }
  assert (HGx4 : (4096 <= Gx)%N) by (clear - HGx HKU; lia).
  destruct (tested_cross cl P lo M r rs Gx ltac:(lia) Hlo0 Hgap HC HGx4) as (C1 & C4 & C5 & C7 & C8 & C9).
  fold K l in C4,C5,C7,C8,C9.
  assert (Hl0 : 0 <= last l 0) by (clear - C7 Hlo0; lia).
  pose proof (ascV_placeG cl P X r (gapsOf P rs ++ [Gx]) ob z Hok Hrun He4 HP1 C1) as HA. cbv zeta in HA.
  fold K in HA. rewrite C8, C9 in HA. rewrite <- (KR_KU P HP1) in HA. fold K UKv in HA.
  assert (Hre : 0 <= gz Gx + 4 * last l 0 - K - UKv) by (unfold gz; clear - HGx Hl0; lia).
  split.
  - exact (HA ltac:(clear - Hre HUK; lia) Hre).
  - cbn [GI]. unfold g'.
    destruct ob as [gf|]; (split; [reflexivity|]).
    + rewrite <- (Z2N.id _ Hre) in Hre. unfold gz in *. clear - HGx Hl0. lia.
    + cbn [GI] in HG. unfold B0, B0of in HG. fold K UKv MR in HG. unfold gz. fold MR. revert HG. generalize (MR + 4). clear - Hl0. intros. lia.
Qed.
Theorem var_merge X r rs g z : GI P M (rs, L6, Some g, None) -> tested cl P lo M r rs ->
  let l := newL P r rs in
  let rl := last l 0 in
  merge_test P D0 rl ->
  let own := Z.to_N ((A + 1) * rl + OG) in
  let gB := Z.to_N (Z.of_N g - 4 - (A * rl + PEv - psi (FE PE tE) 0) - Z.of_nat (cOv PE)) in
  AscV P X r (lvOf P (rs, L6, Some g, None) :: z) (Z.to_N X) (lvOf P (removelast l, own, None, Some gB) :: z) /\
  GI P M (removelast l, own, None, Some gB).
Proof.
  intros HG HC l rl C6 own gB. cbn [GI] in HG. destruct HG as (_ & Hg & Hroom).
  destruct (tested_cross cl P lo M r rs L6 ltac:(lia) Hlo0 Hgap HC HL6) as (C1 & C4 & C5 & C7 & C8 & C9).
  fold K l in C4,C5,C7,C8,C9.
  fold rl in C5,C7.
  assert (Hl0 : 0 <= rl) by (clear - C7 Hlo0; lia).
  assert (HA0:0<=A) by (unfold A;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
  assert (HArl : A * rl <= A * M) by (apply Z.mul_le_mono_nonneg_l; [exact HA0|exact (proj2 C7)]).
  assert (HArl0 : 0 <= A * rl) by (apply Z.mul_nonneg_nonneg; assumption).
  pose proof (class_merge cl Hcl P P4 K D0 eq_refl HD Hhbc X r (gapsOf P rs) g z C1) as HA. cbv zeta in HA.
  rewrite C4, C5 in HA. fold A q PE OG PEv in HA. fold rl in HA.
  assert (B1 : 0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P) by (clear - HD0 Hl0 HMb C7; lia).
  assert (B2 : 0 <= (A + 1) * rl + OG) by (clear - HArl0 Hl0 HOG HKU; lia).
  assert (B3 : A * rl + PEv - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4).
  { fold MR in Hroom. revert Hroom HArl. unfold MR, MRof. fold A q K PE PEv. generalize (A * rl), (A * M), (psi (FE PE tE) 0), (cOv PE), PEv. clear. intros. lia. }
  split; [exact (HA B1 C6 Hg B2 B3)|].
    cbn [GI]. unfold own. rewrite (Z2N.id _ B2). clear - HArl0 Hl0 HOG. lia.
Qed.
Theorem var_carry X r rs g gf z (kc0 jc kk : nat) Y1 z' : GI P M (rs, L6, Some g, Some gf) -> tested cl P lo M r rs ->
  debB Pc = true ->
  let l := newL P r rs in
  let rl := last l 0 in
  merge_test P D0 rl ->
  let psiEd := A * rl + PEv in
  let Yz := psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8) in
  0 <= Yz -> 2 * Yz <= 5 * 4 ^ Z.of_nat PE ->
  winC PE kc0 jc kk (Z.to_N Yz mod 4 ^ N.of_nat (S jc)) = true ->
  let y := Z.of_N gf - Z.of_nat (debc Pc) - U16' P in
  0 <= y -> 0 <= U16' P ->
  let Psi15 := CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)) in
  forall X2 b2 : Z,
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55) ->
  15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')) ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> B0 <= Z.of_N (Y1 - 2) ->
  AscV P X r (lvOf P (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf P (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  GI P M (removelast l, (Y1 - 2)%N, None, None).
Proof.
  intros HG HC Hdebc l rl C6 psiEd Yz HY0 HY5 HWc y Hy HU Psi15 X2 b2 EX2 Eb2 HAV HB.
  cbn [GI] in HG. destruct HG as (_ & Hg).
  destruct (tested_cross cl P lo M r rs L6 ltac:(lia) Hlo0 Hgap HC HL6) as (C1 & C4 & C5 & C7 & C8 & C9).
  fold K l in C4,C5,C7,C8,C9.
  fold rl in C5,C7.
  assert (Hl0 : 0 <= rl) by (clear - C7 Hlo0; lia).
  assert (B1 : 0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P) by (clear - HD0 Hl0 HMb C7; lia).
  assert (HY1 : (2 <= Y1)%N).
  { revert HB. unfold B0, B0of. fold K UKv MR. generalize (MR + 4). clear - HKU. intros. lia. }
  pose proof (class_carry cl Hcl P P4 K D0 eq_refl HD Hhbc X r (gapsOf P rs) g gf z kc0 jc kk Y1 z' C1) as HA.
  cbv zeta in HA. rewrite C4, C5 in HA. fold A q PE Pc P' OG PEv in HA. fold rl in HA. fold psiEd in HA. fold Yz y Psi15 in HA.
  split; [exact (HA B1 C6 Hg Hdebc HY0 HY5 HWc Hy HU X2 b2 EX2 Eb2 HAV HY1)|].
  exact HB.
Qed.
End BeforeAlignment.
