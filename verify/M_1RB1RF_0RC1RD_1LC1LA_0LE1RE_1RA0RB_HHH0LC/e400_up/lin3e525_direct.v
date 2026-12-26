From L3 Require lin3e0_fastphi lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3m3_child lin3r13_psi lin3r19_jump lin3e8_arith lin3e9_unit lin3e9_inv lin3e16_child lin3e16_turn lin3e17_val lin3e17_valb lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law lin3e28_cert lin3e28_carry lin3e30_carry lin3e30_lv2.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e32_lv2 lin3e503_direct lin3e15_cross lin3e15_ucls lin3e40_lvg lin3e525_core.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Direct.
Variable cl : ucl.
Hypothesis C : ClsOb cl.
Variable P : nat.
Hypothesis HP : (4 <= P)%nat.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := (128 * 4 ^ Z.of_nat P)%Z.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Variables K D0 : Z.
Hypothesis HK : K = KR P.
Hypothesis HD : D0 = (2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6))%Z.
Hypothesis Hhbc : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K)%Z.
Theorem class_merge X r gs g z :
  CrossG [cl] P r (gs ++ [L6]) ->
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z -> merge_test P D0 rl -> (4100 <= g)%N ->
  (0 <= (A + 1) * rl + OGc q K true)%Z ->
  (A * rl + PEc q K true - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4)%Z ->
  AscV P X r ((gs ++ [L6], Some g, None) :: z) (Z.to_N X)
       ((map (fun x => Z.to_N (K + 4 - 3 * x)) (removelast (trR K r (map gz gs))) ++ [Z.to_N ((A + 1) * rl + OGc q K true)],
         None, Some (Z.to_N (Z.of_N g - 4 - (A * rl + PEc q K true - psi (FE PE tE) 0) - Z.of_nat (cOv PE)))) :: z).
Proof.
  intros HCZ rl Hband Hres Hg Hown Hroom s n G Hs EX EG.
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  pose proof (pattern_merge cl C P HP K D0 HK HD Hhbc gs s n G Hs HCZ) as MC. cbv zeta in MC. rewrite Er in MC.
  destruct (MC Hband Hres) as (Bs & s1 & n1 & rhoE & nE & HX & EM & OG & PEv & EBl). clear MC.
  fold q PE A rl in OG, PEv.
  destruct (mergeB_ok q s1 n1 _ _ PE rhoE nE 4100 0inf 0inf EM ltac:(clear; lia)) as (_ & HrE & _).
  pose proof (used_psi (FE PE tE) rhoE rhoE (or_introl eq_refl)
                ltac:(change (maxSN (FE PE tE)) with (LpN PE - 1)%N; clear - HrE; lia) ltac:(clear; lia)) as EU.
  rewrite N.sub_diag in EU.
  assert (Hroom' : (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N).
  { revert Hroom EU PEv Hg. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K true),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  pose proof (ascR_merge P s n G (gs ++ [L6]) g z Bs s1 n1 (L6 - ue cl) PE rhoE nE HX EM Hg Hroom') as HA.
  assert (EBl' : map Z.of_N (rev Bs) ++ [Z.of_N (5 + 3 * rhoE + nE)] =
                 X :: (map (fun x => K + 6 - 3 * x)%Z (removelast (trR K r (map gz gs))) ++ [Z.of_N (5 + 3 * rhoE + nE)])).
  { rewrite EBl, EX. reflexivity. }
  destruct (newGs_vals Bs (5 + 3 * rhoE + nE)%N _ _ EBl') as [F1 F2].
  rewrite F2, map_app, map_map in HA. cbn [map] in HA.
  assert (EF : fst (newGs Bs (5 + 3 * rhoE + nE)%N) = Z.to_N X) by (rewrite <- F1, N2Z.id; reflexivity).
  rewrite EF in HA.
  assert (EMp : map (fun x : Z => Z.to_N (K + 6 - 3 * x - 2)) (removelast (trR K r (map gz gs))) =
                map (fun x : Z => Z.to_N (K + 4 - 3 * x)) (removelast (trR K r (map gz gs)))).
  { apply map_ext. intro x. f_equal. lia. }
  rewrite EMp in HA.
  assert (E1 : Z.to_N (Z.of_N (5 + 3 * rhoE + nE) - 2) = Z.to_N ((A + 1) * rl + OGc q K true)).
  { f_equal. revert OG. generalize ((A + 1) * rl)%Z, (OGc q K true). clear. intros. lia. }
  assert (E2 : (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N =
               Z.to_N (Z.of_N g - 4 - (A * rl + PEc q K true - psi (FE PE tE) 0) - Z.of_nat (cOv PE))).
  { revert EU PEv Hroom'. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K true),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  rewrite E1, E2 in HA. exact HA.
Qed.
Theorem class_carry X r gs g gf z (kc0 jc kk : nat) Y1 z' :
  CrossG [cl] P r (gs ++ [L6]) ->
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z -> merge_test P D0 rl -> (4100 <= g)%N ->
  debB Pc = true ->
  let psiEd := (A * rl + PEc q K true)%Z in
  let Yz := (psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8))%Z in
  (0 <= Yz)%Z -> (2 * Yz <= 5 * 4 ^ Z.of_nat PE)%Z ->
  winC PE kc0 jc kk (Z.to_N Yz mod 4 ^ N.of_nat (S jc)) = true ->
  let y := (Z.of_N gf - Z.of_nat (debc Pc) - U16' P)%Z in
  (0 <= y)%Z -> (0 <= U16' P)%Z ->
  let Psi15 := (CD P - 30 * FF Pc * (psiEd - (Z.of_N g - 4)))%Z in
  forall X2 b2 : Z,
  (15 * (X2 - 6) = Psi15 + 15 * ((A + 1) * rl + OGc q K true - 3 - psiEd + (Z.of_N g - 4))
                   + 5 * (2 * FF Pc + 12 * Z.of_nat Pc + 55))%Z ->
  (15 * b2 = Psi15 - 15 * psi (FO P' tE) 0 + 15 * (Z.of_nat (lin3s3_fdesc.usedEndF P' t1) + Z.of_nat (cQ P')))%Z ->
  AscV (Pnx P) X2 (y - b2) z Y1 z' -> (2 <= Y1)%N ->
  AscV P X r ((gs ++ [L6], Some g, Some gf) :: z) (Z.to_N X)
       ((map (fun x => Z.to_N (K + 4 - 3 * x)) (removelast (trR K r (map gz gs))) ++ [(Y1 - 2)%N], None, None) :: z').
Proof.
  intros HCZ rl Hband Hres Hg Hdebc psiEd Yz HY0 HY5 HWc y Hy HU0' Psi15 X2 b2 EX2 Eb2 HAV HY1 s n G Hs EX EG.
  assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  pose proof (pattern_merge cl C P HP K D0 HK HD Hhbc gs s n G Hs HCZ) as MC. cbv zeta in MC. rewrite Er in MC.
  destruct (MC Hband Hres) as (Bs & s1 & n1 & rhoE & nE & HX & EM & OG & PEv & EBl). clear MC.
  fold q PE A rl in OG, PEv. fold psiEd in PEv.
  destruct (mergeB_ok q s1 n1 _ _ PE rhoE nE 4100 0inf 0inf EM ltac:(clear; lia)) as (_ & HrE & _).
  assert (EPE : PE = S Pc) by (unfold PE, Pc, q; clear; lia).
  assert (Hg4 : (8 <= g)%N) by (clear - Hg; lia).
  assert (Eg4 : Z.of_N (g - 4) = (Z.of_N g - 4)%Z) by (clear - Hg4; lia).
  assert (HcertC : certC Pc rhoE (g - 4) kc0 jc kk = true).
  { apply (certC_intro Pc PE rhoE (g - 4) Yz kc0 jc kk EPE ltac:(unfold Pc; clear; lia) HrE ltac:(clear - Hg4; lia)); try assumption.
    unfold Yz. rewrite PEv, Eg4. reflexivity. }
  destruct (certC_dec Pc rhoE (g - 4) kc0 jc kk Hdebc HcertC) as (ct & s2 & inc & HC & Hs2).
  fold P' in HC, Hs2.
  destruct (child_value _ _ _ _ _ _ _ _ _ HC Hs2) as (_ & EV & EI). rewrite <- EPE in EV, EI.
  change (Z.of_nat 4) with 4%Z in EV, EI.
  pose proof (bOf_psi P' s2 Hs2) as EB2.
  pose proof (psiE_cells PE rhoE) as EcE. pose proof (psiO_cells P' s2) as EcO.
  assert (ECD : CD P = (22 * FF Pc ^ 2 - 120 * (Z.of_nat Pc + 3) * (FF Pc + 1) - 127)%Z) by reflexivity.
  assert (E15 : (15 * psi (FO P' tE) s2 = Psi15)%Z).
  { unfold Psi15. rewrite ECD, EV, PEv, Eg4. ring. }
  assert (EXa : Z.of_N (6 + 3 * s2 + (inc + nE)) = X2).
  { rewrite PEv in EcE. rewrite Eg4 in EI.
    revert EX2 E15 EI EcE EcO OG. unfold Psi15.
    generalize (CD P), (FF Pc), (psi (FO P' tE) s2), (cO P' s2), (cE PE rhoE), ((A + 1) * rl)%Z, (OGc q K true), psiEd, (Z.of_nat Pc).
    clear. intros. lia. }
  assert (Eba : Z.of_N (bOf P' s2) = b2).
  { revert Eb2 E15 EB2. unfold Psi15.
    generalize (CD P), (FF Pc), (psi (FO P' tE) s2), (psi (FO P' tE) 0), psiEd, (bOf P' s2),
      (Z.of_nat (lin3s3_fdesc.usedEndF P' t1)), (Z.of_nat (cQ P')). clear. intros. lia. }
  assert (EP' : P' = S (Pnx P)) by (unfold P', Pc, Pnx; clear; lia).
  assert (HAR : AscR (Pnx P) s2 (inc + nE)%N (Z.to_N y) z Y1 z').
  { apply HAV; [rewrite <- EP'; exact Hs2|exact EXa|]. rewrite <- EP', Eba, Z2N.id by exact Hy. clear. lia. }
  assert (EPS : PE = S (2 * P + 3)) by (unfold PE, q; clear; lia).
  assert (EM1 : mergeB (S P) s1 n1 (L6 - ue cl) (dtsN P) = Some (S (2 * P + 3), rhoE, nE)) by (rewrite <- EPS; exact EM).
  assert (HC1 : childChk (2 * P + 3) rhoE (g - 4) ct = Some (S (Pnx P), s2, 4%nat, inc, debc Pc)) by (rewrite <- EP'; exact HC).
  pose proof (ascR_carry P s n G (gs ++ [L6]) g gf z Bs s1 n1 (L6 - ue cl) rhoE nE ct s2 inc (debc Pc) Y1 z'
                HP1 HX EM1 Hg HC1 Hy HU0' HAR) as HA.
  assert (EBl' : map Z.of_N (rev Bs) ++ [Z.of_N Y1] =
                 X :: (map (fun x => K + 6 - 3 * x)%Z (removelast (trR K r (map gz gs))) ++ [Z.of_N Y1])).
  { rewrite EBl, EX. reflexivity. }
  destruct (newGs_vals Bs Y1 _ _ EBl') as [F1 F2].
  rewrite F2, map_app, map_map in HA. cbn [map] in HA.
  assert (EF : fst (newGs Bs Y1) = Z.to_N X) by (rewrite <- F1, N2Z.id; reflexivity).
  rewrite EF in HA.
  assert (EMp : map (fun x : Z => Z.to_N (K + 6 - 3 * x - 2)) (removelast (trR K r (map gz gs))) =
                map (fun x : Z => Z.to_N (K + 4 - 3 * x)) (removelast (trR K r (map gz gs)))).
  { apply map_ext. intro x. f_equal. lia. }
  rewrite EMp in HA.
  assert (E1 : Z.to_N (Z.of_N Y1 - 2) = (Y1 - 2)%N) by (clear - HY1; lia).
  rewrite E1 in HA. exact HA.
Qed.
End Direct.
