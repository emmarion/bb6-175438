(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e12_to_e12_place e15_to_e17_bval e272_to_e424_suffix e27_to_e38_up
 e28_to_e28_merge e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e40_cross.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3m3_child lin3s3_ret lin3r13_psi lin3r19_jump lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_place
 lin3e16_turn lin3e17_val lin3e17_valb lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_merge lin3e28_merge lin3e28_cert lin3e28_carry lin3e30_carry lin3e30_lv2
 lin3e28_free lin3e32_lv2 lin3e15_ucls lin3e15_cross.
Definition geOf (cl : ucl) (G : N) (Gs : list N) : N := match Gs with [] => G | _ => (last Gs 0%N - ue cl)%N end.
Lemma geOf_snoc cl G gs Gl : geOf cl G (gs ++ [Gl]) = (Gl - ue cl)%N.
Proof. unfold geOf. rewrite last_last. destruct gs; reflexivity. Qed.
Lemma geOf_cons cl G G2 Gs : geOf cl G (G2 :: Gs) = geOf cl (G2 - ue cl)%N Gs.
Proof. destruct Gs; reflexivity. Qed.
Theorem crossU_run cl P : uOK cl = true -> URun cl -> (ue cl <= 4096)%N -> (1 <= P)%nat ->
  forall Gs s n G, (s <= 2 * LpN (S P))%N ->
  CrossG cl P (Z.of_N G - Z.of_N (bOf (S P) s)) Gs ->
  exists Bs s1 n1, Crosses P s n G Gs Bs s1 n1 (geOf cl G Gs) /\
    (Z.of_N (geOf cl G Gs) - Z.of_N (bOf (S P) s1) = rAt (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs))%Z /\
    map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s1 + n1)] =
      Z.of_N (6 + 3 * s + n) ::
        map (fun r => KU P + 6 - 3 * r)%Z (removelast (trR (KR P) (Z.of_N G - Z.of_N (bOf (S P) s)) (map gz Gs))).
Proof.
  intros Hok Hrun He HP. induction Gs as [|G2 Gs IH]; intros s n G Hs HC.
  - exists (@nil N), s, n. cbn [geOf map rAt trR removelast rev app].
    split; [apply crosses_nil; exact Hs|]. split; reflexivity.
  - destruct HC as [Big Paid].
    pose proof (Forall_inv Big) as HG2. cbn [map trR] in Paid.
    assert (ERL : forall (x : Z) l, l <> [] -> removelast (x :: l) = x :: removelast l)
      by (intros x l Hl; destruct l; [contradiction|reflexivity]).
    rewrite ERL in Paid by apply trR_ne.
    destruct (Forall_inv Paid) as [H0 HL].
    pose proof (Forall_inv_tail Paid) as HC.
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
    destruct (IH s1 n1 (G2 - ue cl)%N Hs1 (conj (Forall_inv_tail Big) HC)) as (Bs & s' & n' & (HB1 & Hs' & Run2) & HRl & HBl).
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
      rewrite ERL by apply trR_ne. cbn [map]. f_equal. rewrite HBl. f_equal.
      rewrite Erz. rewrite !N2Z.inj_add, !N2Z.inj_mul. change (Z.of_N 6) with 6%Z.
      change (Z.of_N 3) with 3%Z.
      destruct (U 0inf 0inf) as (_ & _ & HU & _). fold s1 n1 in HU. lia.
Qed.
Lemma crossU_last cl P gs (L6 : N) s n G : uOK cl = true -> URun cl -> (ue cl <= 4096)%N -> (1 <= P)%nat ->
  (s <= 2 * LpN (S P))%N ->
  CrossG cl P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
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
Theorem ascV_placeG cl P X r Gs ob z : uOK cl = true -> URun cl -> (ue cl <= 4096)%N -> 1 <= P -> CrossG cl P r Gs ->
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
(* a merge over any proof of the crossing and landing *)
Section AscOf.
Variable cl : ucl.
Variable P : nat.
Variable K : Z.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let Pc := (2 * P + 3)%nat.
Let P' := (2 * Pc + 3)%nat.
Let A := (128 * 4 ^ Z.of_nat P)%Z.
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Definition merged (r rl : Z) (gs : list N) : Prop := forall s n G, (s <= 2 * LpN (S P))%N -> (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r ->
  exists Bs s1 n1 rhoE nE, Crosses P s n G (gs ++ [L6]) Bs s1 n1 (L6 - ue cl) /\
    mergeB (S P) s1 n1 (L6 - ue cl) (dtsN P) = Some (PE, rhoE, nE) /\
    (3 * Z.of_N rhoE + Z.of_N nE + 3 = (A + 1) * rl + OGc q K true)%Z /\
    (psi (FE PE tE) rhoE = A * rl + PEc q K true)%Z /\
    map Z.of_N (rev Bs) = Z.of_N (6 + 3 * s + n) :: map (fun x => K + 6 - 3 * x)%Z (removelast (trR K r (map gz gs))).
Definition child_ok (Y : Z) : Prop := forall rho g, (rho < LpN PE)%N -> (4 <= g)%N -> (psi (FE PE tE) rho - Z.of_N g + (4 * Z.of_nat PE + 8) = Y)%Z ->
  exists ct sf inc, childChk Pc rho g ct = Some (P', sf, 4%nat, inc, debc Pc) /\ (sf <= 2 * LpN P')%N.
Lemma cert_child kc0 jc kk Y : debB Pc = true -> (0 <= Y)%Z -> (2 * Y <= 5 * 4 ^ Z.of_nat PE)%Z ->
  winC PE kc0 jc kk (Z.to_N Y mod 4 ^ N.of_nat (S jc)) = true -> child_ok Y.
Proof.
  intros Hd H0 H5 HW rho g Hr Hg E. assert (EPE : PE = S Pc) by (unfold PE, Pc, q; clear; lia).
  apply (certC_dec Pc rho g kc0 jc kk Hd).
  apply (certC_intro Pc PE rho g Y kc0 jc kk EPE ltac:(unfold Pc; clear; lia) Hr Hg); assumption.
Qed.
(* A certified merge and a merge found by inspecting the digits have
   the same effect once the two prices and the crossed labels agree. *)
Theorem row_merge s n G X rl rs gs g z Bs s1 n1 Ge rhoE nE :
  (1<=P)%nat -> Crosses P s n G gs Bs s1 n1 Ge -> merges P s1 n1 Ge rhoE nE ->
  (4100 <= g)%N ->
  (A * rl + PEc q K true - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4)%Z ->
  (3 * Z.of_N rhoE + Z.of_N nE + 3 = (A + 1) * rl + OGc q K true)%Z ->
  (psi (FE PE tE) rhoE = A * rl + PEc q K true)%Z ->
  map Z.of_N (rev Bs) = X :: map (fun x => K + 6 - 3 * x)%Z rs ->
  AscR P s n G ((gs, Some g, None)::z) (Z.to_N X)
       ((map (fun x => Z.to_N (K + 4 - 3 * x)) rs ++ [Z.to_N ((A + 1) * rl + OGc q K true)],
         None, Some (Z.to_N (Z.of_N g - 4 - (A * rl + PEc q K true - psi (FE PE tE) 0) - Z.of_nat (cOv PE)))) :: z).
Proof.
  intros HP HX EM Hg Hroom OG PEv EBl.
  assert (Ep:PEof P=PE) by (unfold PEof,PE,q;lia).
  pose proof (proj1 EM) as HrE. rewrite Ep in HrE.
  pose proof (used_psi (FE PE tE) rhoE rhoE (or_introl eq_refl)
                ltac:(change (maxSN (FE PE tE)) with (LpN PE - 1)%N; clear - HrE; lia) ltac:(clear; lia)) as EU.
  rewrite N.sub_diag in EU.
  assert (Hroom' : (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N).
  { revert Hroom EU PEv Hg. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K true),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  pose proof (ascR_merge P s n G gs g z Bs s1 n1 Ge PE rhoE nE HP HX EM Ep Hg Hroom') as HA.
  destruct (newGs_labels _ _ _ (5+3*rhoE+nE)%N _ EBl) as [F1 F2].
  rewrite F1,F2 in HA.
  assert (E1 : (5+3*rhoE+nE-2)%N = Z.to_N ((A + 1) * rl + OGc q K true)).
  { revert OG. generalize ((A + 1) * rl)%Z, (OGc q K true). clear. intros. lia. }
  assert (E2 : (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N =
               Z.to_N (Z.of_N g - 4 - (A * rl + PEc q K true - psi (FE PE tE) 0) - Z.of_nat (cOv PE))).
  { revert EU PEv Hroom'. generalize (psi (FE PE tE) rhoE), (psi (FE PE tE) 0), (A * rl)%Z, (PEc q K true),
      (usedFN (FE PE tE) rhoE rhoE), (cOv PE). clear. intros. lia. }
  rewrite E1, E2 in HA. exact HA.
Qed.
End AscOf.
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
  clear - HP.
  destruct P as [|[|p]]; [lia|lia|]. rewrite !LpN_S. pose proof (LpN_pos p). lia.
Qed.
(* the state in which the merge starts *)
Lemma merge_entry gs s n G : (s <= 2 * LpN (S P))%N ->
  CrossG cl P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
  let r := (Z.of_N G - Z.of_N (bOf (S P) s))%Z in
  let rl := rAt K r (map gz gs) in
  (0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P)%Z ->
  exists Bs s1 n1, Crosses P s n G (gs ++ [L6]) Bs s1 n1 (L6 - ue cl) /\ (s1 <= 2 * LpN q)%N /\ (6 <= L6 - ue cl)%N /\
    (Z.of_N (bOf q s1) + (6 * Z.of_N (LpN P) - 4 - Z.of_N (L6 - ue cl)) = K - 4 * rl)%Z /\
    (3 * Z.of_N s1 + Z.of_N n1 = K - 3 * rl)%Z /\
    (psi (FO q tE) (LpN q + 1) - psi (FO q tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF q t1) + Z.of_nat (cQ q) < Z.of_N (bOf q s1))%Z /\
    map Z.of_N (rev Bs) = Z.of_N (6 + 3 * s + n) :: map (fun x => K + 6 - 3 * x)%Z (removelast (trR K r (map gz gs))).
Proof.
  clear Hwin. intros Hs HCZ r rl Hband.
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
  exists Bs, s1, n1. split; [exact HX|]. split; [exact Hs1|]. split; [exact HG6|]. split; [exact Hb|]. split; [exact EU|]. split; [exact Hhb|exact EBl].
Qed.
Lemma mergeU_core gs s n G : (s <= 2 * LpN (S P))%N ->
  CrossG cl P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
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
  destruct (merge_entry gs s n G Hs HCZ Hband) as (Bs & s1 & n1 & HX & Hs1 & HG6 & Hb & EU & Hhb & EBl).
  fold r in Hb, EU, EBl. fold rl in Hb, EU.
  assert (Hband' : (0 <= 2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6) + 4 * rl <= 4 ^ Z.of_nat P)%Z)
    by (rewrite <- HD; exact Hband).
  assert (Hwin' : mwin ent P k0 jw (Z.to_N ((2 * 4 ^ Z.of_nat (S P) - (K + Cw q true) + Z.of_N (6 * LpN P - 6) + 4 * c) mod 4 ^ Z.of_nat (S (S jw)))) = true)
    by (rewrite <- HD; exact Hwin).
  destruct (mergeG_trail ent P k0 jw s1 n1 (L6 - ue cl) K rl c Hs1 HG6 Hb EU Hhb (band6 _ _ Hband') Hres Hwin')
    as (PE1 & rhoE & nE & EM & EP & OG & PEv).
  fold q in OG, PEv, EP. fold PE in EP. subst PE1. fold A in OG, PEv.
  exists Bs, s1, n1, rhoE, nE. split; [exact HX|]. split; [exact EM|]. split; [exact OG|]. split; [exact PEv|exact EBl].
Qed.
End LvU.
End lin3e40_cross.

Module lin3e273_merge.
Import lin3t_round lin3b1_jump lin3m3_child lin3r13_psi lin3e16_turn lin3e19_cert lin3e28_cert lin3e40_cross lin3e272_gate lin3e36_deb.
Definition gate n a j k y := winC n a j k y || frozenGate n a j k y.
Lemma gate_sound P n rho g Y a j k :
 n=S P -> (2<=P)%nat -> (rho<LpN n)%N -> (4<=g)%N ->
 (psi (FE n tE) rho-Z.of_N g+(4*Z.of_nat n+8)=Y)%Z ->
 (0<=Y)%Z -> (2*Y<=5*4^Z.of_nat n)%Z ->
 gate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true ->
 exists ct sf inc, childChk P rho g ct=Some ((2*P+3)%nat,sf,4%nat,inc,debc P) /\
 (sf<=2*LpN (2*P+3))%N.
Proof.
 intros H L R G E B T W. refine (lin3zg_tail.sound_of (fun n y => gate n a j k (y mod 4^N.of_nat (S j))%N=true) _ P n rho g Y H L R G E B ltac:(pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n));lia) W).
 clear. intros P rho g c y Y L R G D A V U W. apply orb_true_iff in W. destruct W as [W|W].
 - exact (cert_numC_sharp P rho g c y Y a j k L R G D A V U W).
 - exact (frozen_childE P rho g c y Y a j k L R G D A V U W).
Qed.
End lin3e273_merge.
