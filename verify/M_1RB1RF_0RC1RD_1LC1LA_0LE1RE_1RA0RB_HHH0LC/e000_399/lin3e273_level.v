From L3 Require lin3d25_window lin3e0_fastphi lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e11_inv lin3e16_child lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law lin3e28_merge lin3e30_carry lin3e27_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e15_ucls lin3e40_lvg lin3e273_merge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section LvGI.
Variable cl : ucl.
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
Let Hlam : 2 <= lam. Proof. exact (proj1 (proj2 HKc)). Qed.
Let HCl : ClsOb cl. Proof. exact (proj1 (proj2 (proj2 HKc))). Qed.
Let Hlo0 : 0 <= lo. Proof. exact (proj1 (proj2 (proj2 (proj2 HKc)))). Qed.
Let HLand : LandOb cl P h c lo M. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 HKc))))). Qed.
Let Hgap : forall r, lo <= r <= M -> 4100 <= KR P + 4 - 3 * r. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))). Qed.
Let HD : D0 = 2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6).
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))). Qed.
Let Hwin : mwin ent P k0 h (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc)))))))). Qed.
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
Let Hok : uOK cl = true. Proof. exact (proj1 HCl). Qed.
Let Hrun : URun cl. Proof. exact (proj1 (proj2 HCl)). Qed.
Let He : (ue cl <= 100)%N. Proof. exact (proj2 (proj2 HCl)). Qed.
Let He4 : (ue cl <= 4096)%N. Proof. clear - He. lia. Qed.
Let B0 := B0of P M.
Local Notation lvOf := (lin3e34_tr.lvOf P).
Local Notation InvL := (lin3e34_tr.InvL P h c lam kap lo M).
Local Notation First := (lin3e34_tr.First h c lam kap lo).
Local Notation capS := (lin3e34_tr.capS lam kap M).
Local Notation newL := (lin3e34_tr.newL P).
Theorem carry_level X r rs g gf z (kc0 jc kk : nat) Y1 z' : InvL (rs, L6, Some g, Some gf) -> First r rs -> capS r rs ->
  let l := newL r rs in
  let rl := last l 0 in
  let psiEd := A * rl + PEv in
  let Yz := psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8) in
  0 <= Yz -> 2 * Yz <= 5 * 4 ^ Z.of_nat PE ->
  gate PE kc0 jc kk (Z.to_N Yz mod 4 ^ N.of_nat (S jc)) = true ->
  let y := Z.of_N gf - Z.of_nat (debc Pc) - U16' P in
  0 <= y -> 0 <= U16' P ->
  let Psi15 := CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)) in
  forall X2 b2 : Z,
  15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55) ->
  15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')) ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> B0 <= Z.of_N (Y1 - 2) ->
  AscV P X r (lvOf (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  InvL (removelast l, (Y1 - 2)%N, None, None) /\ match removelast l with [] => True | x :: _ => x = r end.
Proof.
  intros [HT HG] HF HC l rl psiEd Yz HY0 HY5 HWc y Hy HU Psi15 X2 b2 EX2 Eb2 HAV HB.
  cbn [fst] in HT. cbn [lin3e34_tr.GI] in HG. fold K UKv MR in HG. destruct HG as (_ & Hg).
  destruct (crossG_core cl P h c lam kap lo M ent k0 D0 HKc rs r L6 HT HF HC HL6) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _ & _ & tl & C10). fold K in C4,C5. fold l in C2, C3, C4, C5, C6, C7, C10.
  fold rl in C5, C6, C7.
  assert (Hl0 : 0 <= rl) by (clear - C7 Hlo0; lia).
  assert (B1 : 0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P) by (clear - HD0 Hl0 HMb C7; lia).
  assert (HY1 : (2 <= Y1)%N).
  { revert HB. unfold B0, B0of. fold K UKv MR. generalize (MR + 4). clear - HKU. intros. lia. }
  pose proof (carry_merge cl Hok Hrun He P HP ent k0 h c K D0 eq_refl HD Hwin Hhbc X r (gapsOf P rs) g gf z kc0 jc kk Y1 z' C1) as HA.
  cbv zeta in HA. rewrite C4, C5 in HA. fold A q PE Pc P' OG PEv in HA. fold rl in HA. fold psiEd in HA. fold Yz y Psi15 in HA.
  split; [exact (HA B1 C6 Hg HY0 HY5 HWc Hy HU X2 b2 EX2 Eb2 HAV HY1)|]. split.
  - split; [cbn [fst]; rewrite removelast_firstn_len; apply TrGL_firstn; exact C2|]. exact HB.
  - rewrite C10. apply hd_removelast.
Qed.
End LvGI.
