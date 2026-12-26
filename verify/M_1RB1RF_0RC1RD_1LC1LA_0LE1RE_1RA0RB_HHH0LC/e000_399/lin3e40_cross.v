From L3 Require lin3d25_window lin3e0_fastphi lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3m3_child lin3s3_ret lin3r13_psi lin3r19_jump lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_place lin3e16_child lin3e16_turn lin3e17_val lin3e17_valb lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_merge lin3e27_law lin3e28_merge lin3e28_cert lin3e28_carry lin3e30_carry lin3e30_lv2 lin3e32_merge lin3e32_lv2 lin3e15_ucls lin3e15_cross.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition geOf (cl : ucl) (G : N) (Gs : list N) : N := match Gs with [] => G | _ => (last Gs 0%N - ue cl)%N end.
Lemma geOf_snoc cl G gs Gl : geOf cl G (gs ++ [Gl]) = (Gl - ue cl)%N.
Proof. unfold geOf. rewrite last_last. destruct gs; reflexivity. Qed.
Lemma geOf_cons cl G G2 Gs : geOf cl G (G2 :: Gs) = geOf cl (G2 - ue cl)%N Gs.
Proof. destruct Gs; reflexivity. Qed.
Theorem crossU_run cl P : uOK cl = true -> URun cl -> (ue cl <= 4096)%N -> (1 <= P)%nat ->
  forall Gs s n G, (s <= 2 * LpN (S P))%N ->
  CrossG [cl] P (Z.of_N G - Z.of_N (bOf (S P) s)) Gs ->
  exists Bs s1 n1, Crosses P s n G Gs Bs s1 n1 (geOf cl G Gs) /\
    (Z.of_N (geOf cl G Gs) - Z.of_N (bOf (S P) s1) = rAt (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs))%Z /\
    map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s1 + n1)] =
      Z.of_N (6 + 3 * s + n) ::
        map (fun r => KU P + 6 - 3 * r)%Z (removelast (trR (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs))).
Proof.
  intros Hok Hrun He HP. induction Gs as [|G2 Gs IH]; intros s n G Hs HC.
  - exists (@nil N), s, n. cbn [geOf map rAt trR removelast rev app].
    split; [apply crosses_nil; exact Hs|]. split; reflexivity.
  - cbn [CrossG] in HC. destruct HC as (H0 & (c & Hin & HL) & HG2 & HC).
    destruct Hin as [<-|[]].
    assert (Hb : (bOf (S P) s <= G)%N) by lia.
    assert (Er : Z.to_N (Z.of_N G - Z.of_N (bOf (S P) s)) = (G - bOf (S P) s)%N) by lia.
    rewrite Er in HL. destruct HL as (u & hb & HL).
    assert (U := fun l0 rr => eG_unit_w cl Hok Hrun P HP s n G G2 l0 rr u hb Hs Hb HL HG2).
    cbv zeta in U. destruct (U 0inf 0inf) as (Hs1 & _ & _ & HR & _).
    set (s1 := exSG cl P u hb) in *. set (n1 := exNG cl P u hb) in *.
    set (r := (G - bOf (S P) s)%N) in *.
    assert (Erz : (Z.of_N G - Z.of_N (bOf (S P) s) = Z.of_N r)%Z) by (unfold r; lia).
    assert (Enext : (gz G2 + 4 * (Z.of_N G - Z.of_N (bOf (S P) s)) - KR P = Z.of_N (G2 - ue cl) - Z.of_N (bOf (S P) s1))%Z).
    { rewrite Erz. unfold gz. lia. }
    rewrite Enext in HC.
    destruct (IH s1 n1 (G2 - ue cl)%N Hs1 HC) as (Bs & s' & n' & (HB1 & Hs' & Run2) & HRl & HBl).
    exists (Bs ++ [(6 + 3 * s + n)%N]), s', n'. rewrite geOf_cons.
    split; [|split].
    + split; [apply Forall_app; split; [exact HB1|constructor; [cbv beta; lia|constructor]]|]. split; [exact Hs'|].
      intros l0 rr. destruct (U l0 (trailR Gs rr)) as (_ & _ & _ & _ & Run1).
      cbn [trailR]. eapply evstep_trans; [exact Run1|].
      rewrite btoks_app, ls_app3. cbn [btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + n)) with (6 + 3 * N.to_nat s + N.to_nat n) by lia.
      apply Run2.
    + cbn [map rAt]. rewrite Enext. exact HRl.
    + cbn [map trR]. rewrite Enext.
      rewrite rev_app_distr. cbn [rev app map].
      assert (ERL : forall (x : Z) l, l <> [] -> removelast (x :: l) = x :: removelast l)
        by (intros x l Hl; destruct l; [contradiction|reflexivity]).
      rewrite ERL by apply trR_ne. cbn [map]. f_equal. rewrite HBl. f_equal.
      rewrite Erz. rewrite !N2Z.inj_add, !N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
      change (Z.of_N 3) with 3%Z.
      destruct (U 0inf 0inf) as (_ & _ & HU & _). fold s1 n1 in HU. lia.
Qed.
Lemma crossU_last cl P gs (L6 : N) s n G : uOK cl = true -> URun cl -> (ue cl <= 4096)%N -> (1 <= P)%nat ->
  (s <= 2 * LpN (S P))%N ->
  CrossG [cl] P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
  let r := (Z.of_N G - Z.of_N (bOf (S P) s))%Z in
  let rl := rAt (KR P) r (map gz gs) in
  exists Bs s1 n1, Crosses P s n G (gs ++ [L6]) Bs s1 n1 (L6 - ue cl) /\ (s1 <= 2 * LpN (S P))%N /\
    (Z.of_N (L6 - ue cl) - Z.of_N (bOf (S P) s1) = gz L6 + 4 * rl - KR P)%Z /\
    (3 * Z.of_N s1 + Z.of_N n1 = KR P - 3 * rl)%Z /\
    map Z.of_N (rev Bs) = Z.of_N (6 + 3 * s + n) :: map (fun x => KU P + 6 - 3 * x)%Z (removelast (trR (KR P) r (map gz gs))).
Proof.
  intros Hok Hrun He HP Hs HCZ r rl.
  destruct (crossU_run cl P Hok Hrun He HP (gs ++ [L6]) s n G Hs HCZ) as (Bs & s1 & n1 & HX & ERe & EBl).
  rewrite geOf_snoc in HX, ERe. fold r in ERe, EBl.
  rewrite map_app in ERe, EBl. cbn [map] in ERe, EBl. rewrite rAt_snoc in ERe. rewrite trR_snoc, removelast_last in EBl.
  fold rl in ERe. rewrite (trR_split (KR P) (map gz gs) r), map_app in EBl. cbn [map] in EBl. fold rl in EBl.
  rewrite app_comm_cons in EBl. apply app_inj_tail in EBl as [EB1 EB2].
  exists Bs, s1, n1. split; [exact HX|]. split; [exact (proj1 (proj2 HX))|]. split; [exact ERe|]. split; [|exact EB1].
  rewrite (KR_KU P HP). clear - EB2. lia.
Qed.
Theorem ascV_placeG cl P X r Gs ob z : uOK cl = true -> URun cl -> (ue cl <= 4096)%N -> 1 <= P -> CrossG [cl] P r Gs ->
  let re := rAt (KR P) r (map gz Gs) in
  let UKP := (lin3d25_window.UoN P + lin3s6_kd.KdC P)%Z in
  (0 <= re)%Z -> (0 <= re - UKP)%Z ->
  AscV P X r ((Gs, None, ob) :: z) (Z.to_N X)
       ((map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs))) ++ [(6 * lin3e0_fastphi.LpF P)%N],
         Some (Z.to_N (re - UKP)), ob) :: z).
Proof.
  intros Hok Hrun He HP HCZ re UKP Hre Hg s n G Hs EX EG.
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  destruct (crossU_run cl P Hok Hrun He HP Gs s n G Hs HCZ) as (Bs & s1 & n1 & HX & ERe & EBl).
  pose proof (proj1 (proj2 HX)) as Hs1. set (Ge := geOf cl G Gs) in *.
  rewrite Er in ERe, EBl. fold re in ERe.
  assert (EPl : placeB P s1 Ge = Some (Z.to_N (re - UKP))).
  { unfold placeB.
    assert (E1 : ((s1 <=? 2 * LpN (S P)) && (bOf (S P) s1 <=? Ge))%N = true).
    { apply andb_true_intro. split; apply N.leb_le; [exact Hs1|]. clear - ERe Hre. lia. }
    rewrite E1. cbv zeta.
    assert (E2 : (Z.of_N (Ge - bOf (S P) s1) - lin3d25_window.UoN P - lin3s6_kd.KdC P = re - UKP)%Z).
    { unfold UKP. revert ERe Hre. generalize re, (bOf (S P) s1), (lin3d25_window.UoN P), (lin3s6_kd.KdC P), Ge. clear. intros. lia. }
    rewrite E2. destruct (Z.leb_spec 0 (re - UKP)) as [_|Hn]; [reflexivity|].
    exfalso. revert Hg Hn. generalize (re - UKP)%Z. clear. intros. lia. }
  pose proof (ascR_place P s n G Gs ob z Bs s1 n1 Ge _ HP HX EPl) as HA.
  rewrite EX in EBl.
  destruct (newGs_vals Bs (6 + 3 * s1 + n1)%N _ _ EBl) as [F1 F2].
  rewrite F2, map_map in HA.
  assert (EF : fst (newGs Bs (6 + 3 * s1 + n1)%N) = Z.to_N X) by (rewrite <- F1, N2Z.id; reflexivity).
  rewrite EF in HA.
  assert (EM : map (fun x : Z => Z.to_N (KU P + 6 - 3 * x - 2)) (removelast (trR (KR P) r (map gz Gs))) =
               map (fun x : Z => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs)))).
  { apply map_ext. intro x. f_equal. lia. }
  rewrite EM in HA. exact HA.
Qed.
Section LvU.
Variable cl : ucl.
Hypothesis Hok : uOK cl = true.
Hypothesis Hrun : URun cl.
Hypothesis He : (ue cl <= 100)%N.
Let He4 : (ue cl <= 4096)%N. Proof. clear - He. lia. Qed.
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
Lemma L6_geU : (126 <= 6 * LpN P)%N.
Proof.
  destruct P as [|[|p]]; [lia|lia|]. rewrite !LpN_S. pose proof (LpN_pos p). lia.
Qed.
Lemma mergeU_core gs s n G : (s <= 2 * LpN (S P))%N ->
  CrossG [cl] P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
  let r := (Z.of_N G - Z.of_N (bOf (S P) s))%Z in
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z -> (rl mod 4 ^ Z.of_nat (S jw) = c)%Z ->
  exists Bs s1 n1 rhoE nE, Crosses P s n G (gs ++ [L6]) Bs s1 n1 (L6 - ue cl) /\
    mergeB (S P) s1 n1 (L6 - ue cl) (dtsN P) = Some (PE, rhoE, nE) /\
    (3 * Z.of_N rhoE + Z.of_N nE + 3 = (A + 1) * rl + OGc q K true)%Z /\
    (psi (FE PE tE) rhoE = A * rl + PEc q K true)%Z /\
    map Z.of_N (rev Bs) = Z.of_N (6 + 3 * s + n) :: map (fun x => K + 6 - 3 * x)%Z (removelast (trR K r (map gz gs))).
Proof.
  intros Hs HCZ r rl Hband Hres.
  assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  destruct (crossU_last cl P gs L6 s n G Hok Hrun He4 HP1 Hs HCZ) as (Bs & s1 & n1 & HX & Hs1 & ERe & EU & EBl).
  cbv zeta in ERe, EU, EBl. rewrite <- (KR_KU P HP1), <- HK in EBl. rewrite <- HK in ERe, EU. fold r in ERe, EU, EBl. fold rl in ERe, EU.
  pose proof L6_geU as HL6. assert (EL6 : L6 = (6 * LpN P)%N) by (unfold L6; rewrite lin3e0_fastphi.LpF_eq; reflexivity).
  unfold gz in ERe.
  assert (Hb : (Z.of_N (bOf q s1) + (6 * Z.of_N (LpN P) - 4 - Z.of_N (L6 - ue cl)) = K - 4 * rl)%Z).
  { unfold q. revert ERe. rewrite EL6. generalize (bOf (S P) s1). revert HL6 He. generalize (LpN P), (ue cl). clear. intros. lia. }
  assert (Hhb : (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q) < Z.of_N (bOf q s1))%Z).
  { revert Hhbc Hband Hb. rewrite EL6. revert HL6 He.
    generalize (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q))%Z,
      (4 ^ Z.of_nat P)%Z, D0, K, (bOf q s1), (LpN P), (ue cl). clear. intros. lia. }
  assert (HG6 : (6 <= L6 - ue cl)%N) by (rewrite EL6; clear - HL6 He; lia).
  assert (Hband' : (0 <= 2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6) + 4 * rl <= 4 ^ Z.of_nat P)%Z)
    by (rewrite <- HD; exact Hband).
  assert (Hwin' : mwin ent P k0 jw (Z.to_N ((2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6) + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true)
    by (rewrite <- HD; exact Hwin).
  destruct (mergeG_trail ent P k0 jw s1 n1 (L6 - ue cl) K rl c Hs1 HG6 Hb EU Hhb Hband' Hres Hwin')
    as (PE1 & rhoE & nE & EM & EP & OG & PEv).
  fold q in OG, PEv, EP. fold PE in EP. subst PE1. fold A in OG, PEv.
  exists Bs, s1, n1, rhoE, nE. split; [exact HX|]. split; [exact EM|]. split; [exact OG|]. split; [exact PEv|exact EBl].
Qed.
Theorem ascV_mergeG X r gs g z :
  CrossG [cl] P r (gs ++ [L6]) ->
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
  pose proof (mergeU_core gs s n G Hs HCZ) as MC. cbv zeta in MC. rewrite Er in MC.
  destruct (MC Hband Hres) as (Bs & s1 & n1 & rhoE & nE & HX & EM & OG & PEv & EBl). clear MC.
  fold rl in OG, PEv.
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
Theorem ascV_carryG X r gs g gf z (kc0 jc kk : nat) Y1 z' :
  CrossG [cl] P r (gs ++ [L6]) ->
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
  pose proof (mergeU_core gs s n G Hs HCZ) as MC. cbv zeta in MC. rewrite Er in MC.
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
End LvU.
