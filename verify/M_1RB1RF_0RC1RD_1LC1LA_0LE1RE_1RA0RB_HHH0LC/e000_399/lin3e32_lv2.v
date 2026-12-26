From BusyCoq Require BB62.
From L3 Require lin3d40_bridge lin3e0_fastphi lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3m3_child lin3r13_psi lin3r19_jump lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_inv2 lin3e16_child lin3e16_turn lin3e17_val lin3e17_valb lin3e17_ret lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_merge lin3e27_law lin3e28_merge lin3e28_cert lin3e28_carry lin3e30_carry lin3e30_lv2 lin3e32_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma trR_snoc K gs : forall r g, trR K r (gs ++ [g]) = trR K r gs ++ [(g + 4 * rAt K r gs - K)%Z].
Proof. induction gs as [|a gs IH]; intros r g; cbn [app trR rAt]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma rAt_snoc K gs : forall r g, rAt K r (gs ++ [g]) = (g + 4 * rAt K r gs - K)%Z.
Proof. induction gs as [|a gs IH]; intros r g; cbn [app rAt]; [reflexivity|]. apply IH. Qed.
Lemma trR_split K gs r : trR K r gs = removelast (trR K r gs) ++ [rAt K r gs].
Proof.
  rewrite <- (trR_last K gs r). apply app_removelast_last.
  intro E. pose proof (trR_length K gs r) as HL. rewrite E in HL. discriminate.
Qed.
Lemma crossSt2_Ge P gs : forall s n G Gl, snd (crossSt2 P s n G (gs ++ [Gl])) = (Gl - 100)%N.
Proof.
  induction gs as [|G2 gs IH]; intros s n G Gl.
  - reflexivity.
  - cbn [app crossSt2]. cbv zeta.
    match goal with |- context [crossSt2 P ?a ?b ?c (gs ++ [Gl])] =>
      specialize (IH a b c Gl); destruct (crossSt2 P a b c (gs ++ [Gl])) as [[[Bs s'] n'] Ge] end.
    exact IH.
Qed.
Lemma cross2_last P gs (L6 : N) s n G : (1 <= P)%nat -> (s <= 2 * LpN (S P))%N ->
  CrossZ2 P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
  let r := (Z.of_N G - Z.of_N (bOf (S P) s))%Z in
  let rl := rAt (KR P) r (map gz gs) in
  exists Bs s1 n1, Crosses P s n G (gs ++ [L6]) Bs s1 n1 (L6 - 100) /\ (s1 <= 2 * LpN (S P))%N /\
    (Z.of_N (L6 - 100) - Z.of_N (bOf (S P) s1) = gz L6 + 4 * rl - KR P)%Z /\
    (3 * Z.of_N s1 + Z.of_N n1 = KR P - 3 * rl)%Z /\
    map Z.of_N (rev Bs) = Z.of_N (6 + 3 * s + n) :: map (fun x => KU P + 6 - 3 * x)%Z (removelast (trR (KR P) r (map gz gs))).
Proof.
  intros HP Hs HCZ r rl.
  pose proof (e12_cross2 P HP (gs ++ [L6]) s n G 0inf 0inf Hs HCZ) as E12.
  pose proof (crosses2 P (gs ++ [L6]) s n G HP Hs HCZ) as HX.
  pose proof (crossSt2_Ge P gs s n G L6) as EGe.
  destruct (crossSt2 P s n G (gs ++ [L6])) as [[[Bs s1] n1] Ge]. cbn [snd] in EGe. subst Ge.
  destruct E12 as (Hs1 & ERe & EBl & _). fold r in ERe, EBl.
  rewrite map_app in ERe, EBl. cbn [map] in ERe, EBl. rewrite rAt_snoc in ERe. rewrite trR_snoc, removelast_last in EBl.
  fold rl in ERe. rewrite (trR_split (KR P) (map gz gs) r), map_app in EBl. cbn [map] in EBl. fold rl in EBl.
  rewrite app_comm_cons in EBl. apply app_inj_tail in EBl as [EB1 EB2].
  exists Bs, s1, n1. split; [exact HX|]. split; [exact Hs1|]. split; [exact ERe|]. split; [|exact EB1].
  rewrite (KR_KU P HP). clear - EB2. lia.
Qed.
Lemma ascR_merge P s n G Gs g z Bs s1 n1 Ge PE rhoE nE :
  Crosses P s n G Gs Bs s1 n1 Ge -> mergeB (S P) s1 n1 Ge (dtsN P) = Some (PE, rhoE, nE) -> (4100 <= g)%N ->
  (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N ->
  AscR P s n G ((Gs, Some g, None) :: z) (fst (newGs Bs (5 + 3 * rhoE + nE)%N))
       ((snd (newGs Bs (5 + 3 * rhoE + nE)%N), None,
         Some (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N) :: z).
Proof.
  intros HX EM Hg Hroom Rt Bs0. set (Rz := runsZ (Pnx P) z Rt).
  destruct (mergeB_PE _ _ _ _ _ _ _ EM) as [EPE HP].
  exists Gs. exists (runsA P (Some g) Rz). exists Bs. exists s1. exists n1. exists Ge. exists Bs. exists (5 + 3 * rhoE + nE)%N.
  exists (sRuns (WOv PE) ++ (S0, (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N) :: Rz).
  split; [reflexivity|]. split; [exact HX|]. split.
  - rewrite (denA_some P g _ HP). exact (End_merge (Bs ++ Bs0) P s1 n1 Ge (dtsN P) PE rhoE nE g Rz EM Hg Hroom).
  - rewrite gapsR_new, denZ_cons. change (runsA P None ?x) with x. unfold runsB.
    rewrite sRuns_den, lin3d40_bridge.den_cons1, sRuns_den, lin3d40_bridge.den_cons1. subst PE. reflexivity.
Qed.
Lemma ascR_carry P s n G Gs g gf z Bs s1 n1 Ge rhoE nE ct s2 inc c Y1 z'' :
  (1 <= P)%nat -> Crosses P s n G Gs Bs s1 n1 Ge ->
  mergeB (S P) s1 n1 Ge (dtsN P) = Some (S (2 * P + 3), rhoE, nE) -> (4100 <= g)%N ->
  childChk (2 * P + 3) rhoE (g - 4) ct = Some (S (Pnx P), s2, 4%nat, inc, c) ->
  let y := (Z.of_N gf - Z.of_nat c - U16' P)%Z in
  (0 <= y)%Z -> (0 <= U16' P)%Z ->
  AscR (Pnx P) s2 (inc + nE)%N (Z.to_N y) z Y1 z'' ->
  AscR P s n G ((Gs, Some g, Some gf) :: z) (fst (newGs Bs Y1)) ((snd (newGs Bs Y1), None, None) :: z'').
Proof.
  intros HP HX EM Hg HC y Hy HU HAR Rt Bs0.
  destruct (HAR Rt (Bs ++ Bs0)) as (Gs2 & Rr3 & Bs2 & s3 & n3 & Ge3 & BsN2 & a & Rr & EZ & HX2 & HE2 & EG2).
  set (Rz := runsZ (Pnx P) z Rt) in *.
  exists Gs. exists (runsA P (Some g) (runsB P (Some gf) Rz)). exists Bs. exists s1. exists n1. exists Ge. exists (BsN2 ++ Bs).
  exists a. exists Rr.
  split; [reflexivity|]. split; [exact HX|]. split.
  - rewrite (denA_some P g _ HP). unfold runsB. rewrite sRuns_den, lin3d40_bridge.den_cons1.
    rewrite EZ, trailRuns_den.
    assert (EPP : PEof P = S (2 * P + 3)) by (unfold PEof; clear; lia). rewrite EPP.
    assert (Hyc : (Z.of_nat c + U16' P <= Z.of_N gf)%Z) by (unfold y in Hy; clear - Hy; lia).
    replace (N.to_nat gf) with (c + (N.to_nat gf - c))%nat by (clear - Hyc HU; lia).
    rewrite <- app_assoc.
    eapply (End_carry (Bs ++ Bs0) P s1 n1 Ge (dtsN P) (S (2 * P + 3)) rhoE nE g (2 * P + 3) ct (Pnx P) s2 4 inc c
              (N.to_nat gf - c) (Z.to_N y) Gs2 Bs2 s3 n3 Ge3 (den Rr3 0inf) (BsN2 ++ Bs ++ Bs0) a Rr EM Hg eq_refl HC).
    + change (Z.of_nat 4) with 4%Z. unfold U16' in Hyc, HU. clear - Hyc HU. lia.
    + change (Z.of_nat 4) with 4%Z. unfold y, U16' in *. clear - Hy Hyc HU. lia.
    + exact HX2.
    + exact HE2.
  - rewrite gapsR_app, EG2, gapsR_new, denZ_cons. reflexivity.
Qed.
Section Lv2.
Variable P : nat.
Hypothesis HP : (2 <= P)%nat.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := (128 * 4 ^ Z.of_nat P)%Z.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Variables (ent : bool) (k0 jw : nat) (c : Z).
Variables K D0 : Z.
Hypothesis HK : K = KR P.
Hypothesis HD : D0 = (2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6))%Z.
Hypothesis Hwin : mwin ent P k0 jw (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true.
Hypothesis Hhbc : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q)
                   + 96 + 4 ^ Z.of_nat P - D0 < K)%Z.
Lemma L6_ge : (126 <= 6 * LpN P)%N.
Proof.
  destruct P as [|[|p]]; [lia|lia|]. rewrite !LpN_S. pose proof (LpN_pos p). lia.
Qed.
Lemma merge2_core gs s n G : (s <= 2 * LpN (S P))%N ->
  CrossZ2 P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
  let r := (Z.of_N G - Z.of_N (bOf (S P) s))%Z in
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z -> (rl mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  exists Bs s1 n1 rhoE nE, Crosses P s n G (gs ++ [L6]) Bs s1 n1 (L6 - 100) /\
    mergeB (S P) s1 n1 (L6 - 100) (dtsN P) = Some (PE, rhoE, nE) /\
    (3 * Z.of_N rhoE + Z.of_N nE + 3 = (A + 1) * rl + OGc q K true)%Z /\
    (psi (FE PE tE) rhoE = A * rl + PEc q K true)%Z /\
    map Z.of_N (rev Bs) = Z.of_N (6 + 3 * s + n) :: map (fun x => K + 6 - 3 * x)%Z (removelast (trR K r (map gz gs))).
Proof.
  intros Hs HCZ r rl Hband Hres.
  assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  destruct (cross2_last P gs L6 s n G HP1 Hs HCZ) as (Bs & s1 & n1 & HX & Hs1 & ERe & EU & EBl).
  cbv zeta in ERe, EU, EBl. rewrite <- (KR_KU P HP1), <- HK in EBl. rewrite <- HK in ERe, EU. fold r in ERe, EU, EBl. fold rl in ERe, EU.
  pose proof L6_ge as HL6. assert (EL6 : L6 = (6 * LpN P)%N) by (unfold L6; rewrite lin3e0_fastphi.LpF_eq; reflexivity).
  unfold gz in ERe.
  assert (Hb : (Z.of_N (bOf q s1) + (6 * Z.of_N (LpN P) - 4 - Z.of_N (L6 - 100)) = K - 4 * rl)%Z).
  { unfold q. revert ERe. rewrite EL6. generalize (bOf (S P) s1). revert HL6. generalize (LpN P). clear. intros. lia. }
  assert (Hhb : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q) < Z.of_N (bOf q s1))%Z).
  { revert Hhbc Hband Hb. rewrite EL6. revert HL6.
    generalize (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q))%Z,
      (4 ^ Z.of_nat P)%Z, D0, K, (bOf q s1), (LpN P). clear. intros. lia. }
  assert (HG6 : (6 <= L6 - 100)%N) by (rewrite EL6; clear - HL6; lia).
  assert (Hband' : (0 <= 2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6) + 4 * rl <= 4 ^ Z.of_nat P)%Z)
    by (rewrite <- HD; exact Hband).
  assert (Hwin' : mwin ent P k0 jw (Z.to_N ((2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6) + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true)
    by (rewrite <- HD; exact Hwin).
  destruct (mergeG_trail ent P k0 jw s1 n1 (L6 - 100) K rl c Hs1 HG6 Hb EU Hhb Hband' Hres Hwin')
    as (PE1 & rhoE & nE & EM & EP & OG & PEv).
  fold q in OG, PEv, EP. fold PE in EP. subst PE1. fold A in OG, PEv.
  exists Bs, s1, n1, rhoE, nE. split; [exact HX|]. split; [exact EM|]. split; [exact OG|]. split; [exact PEv|exact EBl].
Qed.
Theorem ascV_merge2 X r gs g z :
  CrossZ2 P r (gs ++ [L6]) ->
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z -> (rl mod 4 ^ Z.of_nat (S jw) = c)%Z -> (4100 <= g)%N ->
  (0 <= (A + 1) * rl + OGc q K true)%Z ->
  (A * rl + PEc q K true - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4)%Z ->
  AscV P X r ((gs ++ [L6], Some g, None) :: z) (Z.to_N X)
       ((map (fun x => Z.to_N (K + 4 - 3 * x)) (removelast (trR K r (map gz gs))) ++ [Z.to_N ((A + 1) * rl + OGc q K true)],
         None, Some (Z.to_N (Z.of_N g - 4 - (A * rl + PEc q K true - psi (FE PE tE) 0) - Z.of_nat (cOv PE)))) :: z).
Proof.
  intros HCZ rl Hband Hres Hg Hown Hroom s n G Hs EX EG.
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  pose proof (merge2_core gs s n G Hs HCZ) as MC. cbv zeta in MC. rewrite Er in MC.
  destruct (MC Hband Hres) as (Bs & s1 & n1 & rhoE & nE & HX & EM & OG & PEv & EBl). clear MC.
  fold rl in OG, PEv.
  destruct (mergeB_ok q s1 n1 _ _ PE rhoE nE 4100 0inf 0inf EM ltac:(clear; lia)) as (_ & HrE & _).
  pose proof (used_psi (FE PE tE) rhoE rhoE (or_introl eq_refl)
                ltac:(change (maxSN (FE PE tE)) with (LpN PE - 1)%N; clear - HrE; lia) ltac:(clear; lia)) as EU.
  rewrite N.sub_diag in EU.
  assert (Hroom' : (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N).
  { revert Hroom EU PEv Hg. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K true),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  pose proof (ascR_merge P s n G (gs ++ [L6]) g z Bs s1 n1 (L6 - 100) PE rhoE nE HX EM Hg Hroom') as HA.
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
Theorem ascV_carry2 X r gs g gf z (kc0 jc kk : nat) Y1 z' :
  CrossZ2 P r (gs ++ [L6]) ->
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z -> (rl mod 4 ^ Z.of_nat (S jw) = c)%Z -> (4100 <= g)%N ->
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
  pose proof (merge2_core gs s n G Hs HCZ) as MC. cbv zeta in MC. rewrite Er in MC.
  destruct (MC Hband Hres) as (Bs & s1 & n1 & rhoE & nE & HX & EM & OG & PEv & EBl). clear MC.
  fold rl in OG, PEv. fold psiEd in PEv.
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
  assert (EM1 : mergeB (S P) s1 n1 (L6 - 100) (dtsN P) = Some (S (2 * P + 3), rhoE, nE)) by (rewrite <- EPS; exact EM).
  assert (HC1 : childChk (2 * P + 3) rhoE (g - 4) ct = Some (S (Pnx P), s2, 4%nat, inc, debc Pc)) by (rewrite <- EP'; exact HC).
  pose proof (ascR_carry P s n G (gs ++ [L6]) g gf z Bs s1 n1 (L6 - 100) rhoE nE ct s2 inc (debc Pc) Y1 z'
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
End Lv2.
