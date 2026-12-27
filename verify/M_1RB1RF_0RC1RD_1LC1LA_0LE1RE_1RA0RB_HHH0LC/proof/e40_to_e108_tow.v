(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_z09_cross c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc
 d44_to_e24_end_p1 e103_to_xv8_ftr e12_to_e17_bval e16_to_e16_chk e17_to_f74_low e27_to_e28_merge e27_to_xv8_fall m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e40_cross.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3m3_child lin3s3_ret lin3r13_psi lin3r19_jump lin3s7_blk lin3e8_arith lin3e9_unit lin3e9_inv
 lin3e12_inv2 lin3e12_place lin3e16_child lin3e16_turn lin3e17_val lin3e17_valb lin3e19_cert lin3e20_asc lin3e20_zone lin3e27_merge lin3e27_law
 lin3e28_merge lin3e28_cert lin3e28_carry lin3e30_carry lin3e30_lv2 lin3e28_free lin3e32_lv2 lin3e15_ucls lin3e15_cross lin3e15_inst.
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
Lemma CrossZ2_G P Gs : forall rz, CrossZ2 P rz Gs -> CrossG [ucfz] P rz Gs.
Proof.
  induction Gs as [|G Gs IH]; intros rz H; [exact I|]. destruct H as (H0 & HL & HG & H).
  split; [exact H0|]. split; [exists ucfz; split; [left; reflexivity|exact (LandP2_G _ _ HL)]|]. split; [exact HG|exact (IH _ H)].
Qed.
(* one merge step and one carry step over any proof that the landing merges and that the child runs *)
Section AscOf.
Variable cl : ucl.
Variable P : nat.
Hypothesis HP1 : (1 <= P)%nat.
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
Theorem asc_merge_of X r rl gs g z :
  merged r rl gs -> (4100 <= g)%N ->
  (0 <= (A + 1) * rl + OGc q K true)%Z ->
  (A * rl + PEc q K true - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4)%Z ->
  AscV P X r ((gs ++ [L6], Some g, None) :: z) (Z.to_N X)
       ((map (fun x => Z.to_N (K + 4 - 3 * x)) (removelast (trR K r (map gz gs))) ++ [Z.to_N ((A + 1) * rl + OGc q K true)],
         None, Some (Z.to_N (Z.of_N g - 4 - (A * rl + PEc q K true - psi (FE PE tE) 0) - Z.of_nat (cOv PE)))) :: z).
Proof.
  intros MC Hg Hown Hroom s n G Hs EX EG.
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  destruct (MC s n G Hs Er) as (Bs & s1 & n1 & rhoE & nE & HX & EM & OG & PEv & EBl).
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
Theorem asc_carry_of X r rl gs g gf z Y1 z' : 
  merged r rl gs -> (4100 <= g)%N ->
  let psiEd := (A * rl + PEc q K true)%Z in
  let Yz := (psiEd - (Z.of_N g - 4) + (4 * Z.of_nat PE + 8))%Z in
  child_ok Yz ->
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
  intros MC Hg psiEd Yz HWc y Hy HU0' Psi15 X2 b2 EX2 Eb2 HAV HY1 s n G Hs EX EG.
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  destruct (MC s n G Hs Er) as (Bs & s1 & n1 & rhoE & nE & HX & EM & OG & PEv & EBl).
  fold psiEd in PEv.
  destruct (mergeB_ok q s1 n1 _ _ PE rhoE nE 4100 0inf 0inf EM ltac:(clear; lia)) as (_ & HrE & _).
  assert (EPE : PE = S Pc) by (unfold PE, Pc, q; clear; lia).
  assert (Hg4 : (8 <= g)%N) by (clear - Hg; lia).
  assert (Eg4 : Z.of_N (g - 4) = (Z.of_N g - 4)%Z) by (clear - Hg4; lia).
  destruct (HWc rhoE (g - 4)%N HrE ltac:(clear - Hg4; lia) ltac:(unfold Yz; rewrite PEv, Eg4; reflexivity)) as (ct & s2 & inc & HC & Hs2).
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
  CrossG [cl] P (Z.of_N G - Z.of_N (bOf (S P) s)) (gs ++ [L6]) ->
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

Module lin3e108_tow.
Import lin3k_phi lin3b1_jump lin3d25_window lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_place lin3e8_arith lin3e20_asc lin3e20_zone Znumtheory
 Zpow_facts lin3e30_lv2 lin3b2_rle lin3e12_ret lin3e24_end lin3e24_law lin3e24_coord lin3e108_end lin3e108_l1 lin3e15_ucls lin3e15_cross lin3e40_cross
 lin3e103_asc.
Local Open Scope Z_scope.
Lemma tl_app108 {A} (a b : list A) : a <> [] -> tl (a ++ b) = tl a ++ b.
Proof. destruct a; [contradiction|reflexivity]. Qed.
Lemma last_app108 {A} (a b : list A) d : b <> [] -> last (a ++ b) d = last b d.
Proof.
  intro Hb. induction a as [|x a IH]; [reflexivity|]. cbn [app]. destruct (a ++ b) as [|y l] eqn:E.
  - destruct a; [cbn in E; contradiction|discriminate].
  - exact IH.
Qed.
Lemma lean_chainG clK K H g t Rt (d : Z) : uOK clK = true -> URun clK -> (ue clK <= 4096)%N -> (1 <= K)%nat ->
  LandG clK K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  Z.of_N g = Z.of_N H - 4 * d - 12 -> Z.of_N t = 3 * d + 14 ->
  forall j Bs G, Z.of_N G = UKg (S (K + j)) - d ->
  End24 Bs (K + j) (freshN (S (K + j))) 2 G (trailR [H] (den Rt 0inf))
        (t :: frB K (S j) ++ Bs) (N.of_nat (6 * Lp K + 2)) (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intros Hok Hrun He HK HL Hd HH Hg Ht. induction j as [|j IH]; intros Bs G HG.
  - rewrite Nat.add_0_r in *.
    destruct (fresh_gap K G d HK HG ltac:(lia)) as [Hb Er].
    set (s := freshN (S K)) in *. set (r := (G - bOf (S K) s)%N) in *.
    assert (Er' : r = Z.to_N (UKg K - d)) by lia.
    rewrite <- Er' in HL. destruct HL as (u & hb & HL).
    pose proof (fun l0 rr => eG_unit_w clK Hok Hrun K HK s 2 G H l0 rr u hb (fresh_le (S K)) Hb HL HH) as U. cbv zeta in U. fold r in U.
    destruct (U 0inf 0inf) as (Hs' & _ & EU & ER & _).
    set (s' := exSG clK K u hb) in *. set (n' := exNG clK K u hb) in *.
    pose proof (KR_UKg K HK) as EKR. pose proof (KR_KU K HK) as EKU.
    assert (EPl : placeB K s' (H - ue clK) = Some g).
    { unfold placeB. replace ((s' <=? 2 * LpN (S K)) && (bOf (S K) s' <=? H - ue clK))%N with true.
      - cbv zeta.
        replace (Z.of_N (H - ue clK - bOf (S K) s') - lin3d25_window.UoN K - lin3s6_kd.KdC K) with (Z.of_N g).
        + replace (0 <=? Z.of_N g) with true by (symmetry; apply Z.leb_le; lia). rewrite N2Z.id. reflexivity.
        + pose proof (UKg_C K). clear - EKR ER Er Er' H0 HH Hg r s s';lia.
      - symmetry. apply andb_true_intro. split; apply N.leb_le; [exact Hs'|lia]. }
    apply (E_cross Bs K s 2 G [H] [(6 + 3 * s + 2)%N] s' n' (H - ue clK)%N).
    + split; [constructor; [lia|constructor]|]. split; [exact Hs'|]. intros l0 rr.
      destruct (U l0 rr) as (_ & _ & _ & _ & Run). cbn [trailR btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + 2)) with (6 + 3 * N.to_nat s + N.to_nat 2)%nat by lia. exact Run.
    + cbn [app]. unfold s. rewrite fresh_block. change (frB K 1) with [N.of_nat (6 * Lp (K + 1) + 2)]. cbn [app].
      replace (K + 1)%nat with (S K) by lia.
      replace t with (6 + 3 * s' + n')%N by lia.
      exact (E_place _ K s' n' (H - ue clK)%N g Rt HK EPl).
  - pose proof (UKg_le K HK (S j)) as Hmono. replace (K + S j)%nat with (S (K + j)) in *  by lia.
    destruct (fresh_gap (S (K + j)) G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    specialize (IH ((6 + 3 * freshN (S (S (K + j))) + 2)%N :: Bs) (G - bOf (S (S (K + j))) (freshN (S (S (K + j)))))%N Er).
    rewrite frB_S, <- app_assoc. cbn [app]. rewrite <- fresh_block.
    replace (K + S (S j))%nat with (S (S (K + j))) by lia.
    apply (E_desc Bs (S (K + j)) (freshN (S (S (K + j)))) 2 G); [(clear - HK;lia)|apply fresh_le|exact Hb|].
    replace (S (K + j) - 1)%nat with (K + j)%nat by lia. exact IH.
Qed.
Theorem lean_endG clK K j Bs s n G H g t Rt : uOK clK = true -> URun clK -> (ue clK <= 4096)%N -> (1 <= K)%nat ->
  (s <= 2 * LpN (S (K + S j)))%N -> (bOf (S (K + S j)) s <= G)%N ->
  let d := UKg (K + S j) - Z.of_N (G - bOf (S (K + S j)) s) in
  LandG clK K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  Z.of_N g = Z.of_N H - 4 * d - 12 -> Z.of_N t = 3 * d + 14 ->
  End24 Bs (K + S j) s n G (trailR [H] (den Rt 0inf))
        (t :: frB K (S j) ++ (6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp K + 2)) (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intros Hok Hrun He HK Hs Hb d HL Hd HH Hg Ht.
  apply (E_desc Bs (K + S j) s n G); [lia|exact Hs|exact Hb|].
  replace (K + S j - 1)%nat with (K + j)%nat by lia.
  replace (K + S j)%nat with (S (K + j)) by lia.
  apply (lean_chainG clK K H g t Rt d Hok Hrun He HK HL Hd HH Hg Ht j).
  unfold d. replace (K + S j)%nat with (S (K + j)) by lia. lia.
Qed.
Theorem ascW_lean cl clK P K jj X r G Gs1 H Gs2 oa ob z Rt :
  uOK cl = true -> URun cl -> (ue cl <= 4096)%N -> uOK clK = true -> URun clK -> (ue clK <= 4096)%N ->
  (1 <= K)%nat -> P = (K + S jj)%nat -> CrossG [cl] P r Gs1 ->
  let re := rAt (KR P) r (map gz Gs1) in
  let d := UKg P - re in
  0 <= re -> LandG clK K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N -> 0 <= Z.of_N H - 4 * d - 12 -> 0 <= 3 * d + 14 ->
  AscW P X r G ((Gs1 ++ H :: Gs2, oa, ob) :: z) Rt (Z.to_N X)
       [(map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs1))) ++ [(6 * lin3e0_fastphi.LpF P)%N], None, None)]
       (leanRuns K jj (Z.to_N (3 * d + 14)) (Z.to_N (Z.of_N H - 4 * d - 12))
          (trailRuns Gs2 (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt))))).
Proof.
  intros Hok Hrun He HokK HrunK HeK HK EP HCZ re d Hre HL Hd HH Hg Ht s n Hs EX EG l0 _.
  assert (HP : (1 <= P)%nat) by lia.
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  destruct (crossU_run cl P Hok Hrun He HP Gs1 s n G Hs HCZ) as (Bs & s1 & n1 & HX & ERe & EBl).
  pose proof HX as (HB & Hs1 & RunX). set (Ge := geOf cl G Gs1) in *.
  rewrite Er in ERe, EBl. fold re in ERe.
  set (Rt2 := trailRuns Gs2 (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))).
  set (g := Z.to_N (Z.of_N H - 4 * d - 12)). set (t := Z.to_N (3 * d + 14)).
  assert (Hb : (bOf (S P) s1 <= Ge)%N) by (clear - ERe Hre; lia).
  assert (Ed : UKg P - Z.of_N (Ge - bOf (S P) s1) = d) by (unfold d; clear - ERe Hre; lia).
  pose proof (lean_endG clK K jj Bs s1 n1 Ge H g t Rt2 HokK HrunK HeK HK) as HE.
  rewrite <- EP in HE. cbv zeta in HE. rewrite Ed in HE.
  specialize (HE Hs1 Hb HL Hd HH ltac:(unfold g; rewrite Z2N.id by exact Hg; reflexivity) ltac:(unfold t; rewrite Z2N.id by exact Ht; reflexivity)).
  destruct (end24_run l0 _ _ _ _ _ _ _ _ _ HE HB) as (Run & HB' & Ha).
  exists (t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs), (N.of_nat (6 * Lp K + 2)), (trRuns (dtr K) (endRuns g Rt2)).
  split; [|split; [exact HB'|split; [exact Ha|]]].
  - eapply evstep_progress_trans; [|exact Run].
    unfold Arr, denZ. cbn [runsZ btoks flat_map]. fold Rt2.
    change (trailRuns (Gs1 ++ H :: Gs2) (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))) with (trailRuns (Gs1 ++ H :: Gs2) (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))).
    rewrite trailRuns_den, trailR_app. cbn [trailR]. rewrite <- trailRuns_den. fold Rt2.
    exact (RunX l0 _).
  - rewrite gapsR_new, newGs_gen. cbn [fst snd].
    unfold denZ. cbn [runsZ runsA runsB]. rewrite !trailRuns_den.
    assert (EL : last (t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) (N.of_nat (6 * Lp K + 2)) = Z.to_N X /\
                 tl (map (fun b => (b - 2)%N) (rev (N.of_nat (6 * Lp K + 2) :: t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs))) =
                 (map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs1))) ++ [(6 * lin3e0_fastphi.LpF P)%N]) ++ leanGs K jj t).
    { rewrite EX in EBl.
      destruct (newGs_vals Bs (6 + 3 * s1 + n1)%N _ _ EBl) as [F1 F2]. rewrite newGs_gen in F1, F2. cbn [fst snd] in F1, F2.
      split.
      - change (t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) with ((t :: frB K (S jj)) ++ (6 + 3 * s1 + n1)%N :: Bs).
        rewrite last_app108 by discriminate. rewrite last_cons108, <- F1, N2Z.id. reflexivity.
      - change (N.of_nat (6 * Lp K + 2) :: t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs)
          with ([N.of_nat (6 * Lp K + 2); t] ++ frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs).
        rewrite !rev_app_distr. rewrite map_app, map_app.
        assert (Hne : map (fun b : N => (b - 2)%N) (rev ((6 + 3 * s1 + n1)%N :: Bs)) <> []).
        { intro E. apply (f_equal (@length N)) in E. rewrite length_map, length_rev in E. discriminate E. }
        rewrite tl_app108.
        2:{ intro E. apply app_eq_nil in E. exact (Hne (proj1 E)). }
        rewrite tl_app108 by exact Hne. rewrite F2.
        rewrite map_map. unfold leanGs. rewrite frB_S, rev_app_distr. cbn [rev app map].
        rewrite <- !app_assoc. cbn [app]. f_equal; [apply map_ext; intro x; f_equal; lia|].
        f_equal; [rewrite <- EP, lin3e0_fastphi.LpF_eq, LpN_eq; lia|]. f_equal. f_equal. f_equal. lia. }
    destruct EL as [E1 E2]. rewrite E1, E2. unfold leanRuns. rewrite trailR_app, trailRuns_den. reflexivity.
Qed.
Lemma WokG_down cl P K h c c' : WokG (AP P) cl P h c = true -> (h <= K)%nat -> (K <= P)%nat -> c' mod 4 = Z.of_N (ub cl) ->
  (AP K + uD cl - (c' - c' mod 4)) mod mZ h = (AP P + uD cl - (c - c mod 4)) mod mZ h -> WokG (AP K) cl K h c' = true.
Proof.
  unfold WokG. cbv zeta. intros H HhK HKP Hc' E. rewrite E.
  set (Ym := Z.to_N ((AP P + uD cl - (c - c mod 4)) mod mZ h)) in *. set (om := lowW Ym h) in *.
  set (k := (h - length (uvi cl))%nat) in *.
  apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  rewrite H3, H4, (proj2 (Nat.leb_le h K) HhK), (proj2 (Z.eqb_eq _ _) Hc'). cbn [andb].
  destruct (okGS (firstn k om ++ uvi cl)) as [[l1 s1]|]; [|discriminate].
  destruct (okGS (firstn k om ++ uvo cl)) as [[l2 s2]|]; [|discriminate].
  apply andb_prop in H5 as [A B]. apply N.leb_le in A, B. apply andb_true_intro. split; apply N.leb_le; (first [clear - A B E HKP; lia | clear - A E HKP; lia | clear - B E HKP; lia | lia]).
Qed.
Theorem landG_down cl P K h c (rho : Z) : (1 <= K)%nat -> WokG (AP P) cl P h c = true -> (h <= K)%nat -> (K <= P)%nat ->
  rho mod mZ h = c -> RangeZG cl K (rho - UKg P + UKg K) -> LandG cl K (Z.to_N (rho - UKg P + UKg K)).
Proof.
  intros HK HW HhK HKP Hres HR.
  set (rK := rho - UKg P + UKg K) in *.
  assert (HrK : 0 <= rK) by (destruct HR as [Hlo _]; lia).
  assert (Hc4 : c mod 4 = Z.of_N (ub cl)).
  { unfold WokG in HW. cbv zeta in HW. apply andb_prop in HW as [HW _]. apply andb_prop in HW as [HW _]. apply andb_prop in HW as [HW _].
    apply andb_prop in HW as [_ HW]. apply Z.eqb_eq in HW. exact HW. }
  pose proof (mZ_pos h) as Hm.
  destruct (Uout_mod4 P) as [u1 E1]. destruct (Kd_mod4 P) as [k1 F1]. destruct (Uout_mod4 K) as [u2 E2]. destruct (Kd_mod4 K) as [k2 F2].
  assert (Hr4 : rK mod 4 = Z.of_N (ub cl)).
  { unfold rK, UKg. rewrite E1, F1, E2, F2. replace (rho - (4 * u1 + 4 * k1) + (4 * u2 + 4 * k2)) with (rho + (u2 + k2 - u1 - k1) * 4) by lia.
    rewrite Z.mod_add by lia. rewrite <- (mod_mZ_4 h), Hres. exact Hc4. }
  apply (WokG_land cl K h (rK mod mZ h) (Z.to_N rK)).
  - apply (WokG_down cl P K h c (rK mod mZ h) HW HhK HKP).
    + rewrite mod_mZ_4. exact Hr4.
    + assert (HPK : (1 <= P)%nat) by lia.
      pose proof (AP_UKg K HK) as A1. pose proof (AP_UKg P HPK) as A2.
      destruct (LpN_diff K (P - K)) as [q Eq]. replace (K + (P - K))%nat with P in Eq by (clear - HK HKP Hm;lia).
      assert (Ed : exists q', 4 ^ Z.of_nat (S K) = q' * mZ h).
      { exists (4 ^ Z.of_nat (K - h)). unfold mZ. rewrite <- Z.pow_add_r by (clear - HK Hm;lia). f_equal. lia. }
      destruct Ed as [q' Eq'].
      rewrite mod_mZ_4, Hr4, Hc4.
      assert (X : forall a b, (a - (b mod mZ h - Z.of_N (ub cl))) mod mZ h = (a - (b - Z.of_N (ub cl))) mod mZ h).
      { intros a b. rewrite (Z.mod_eq b (mZ h)) by lia.
        replace (a - (b - mZ h * (b / mZ h) - Z.of_N (ub cl))) with (a - (b - Z.of_N (ub cl)) + (b / mZ h) * mZ h) by lia. apply Z.mod_add. lia. }
      rewrite X, <- Hres, X.
      assert (EL : Z.of_N (LpN P) - Z.of_N (LpN K) = q * q' * mZ h) by (rewrite Eq, Eq'; ring).
      replace (AP K + uD cl - (rK - Z.of_N (ub cl))) with (AP P + uD cl - (rho - Z.of_N (ub cl)) + (2 * q * q') * mZ h) by (unfold rK; lia).
      apply Z.mod_add. lia.
  - rewrite Z2N.id by exact HrK. reflexivity.
  - rewrite Z2N.id by exact HrK. exact HR.
Qed.
End lin3e108_tow.
