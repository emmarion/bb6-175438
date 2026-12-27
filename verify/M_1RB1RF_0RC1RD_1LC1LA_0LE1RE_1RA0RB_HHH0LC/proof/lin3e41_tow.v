From L3 Require Import b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d31_to_e16_pi e16_to_e16_chk e17_to_f74_low e26_to_e485_digits e27_to_e28_merge
 e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e39_to_e365_tight e39_to_e523_paid e39_to_w08_pow m1_to_m2_reent.
From L3 Require lin3e0_fastphi lin3e16_child.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3b1_jump lin3e19_cert lin3e9_unit lin3e9_inv lin3e27_geo lin3e36_deb lin3e15_ucls lin3e41_cyc.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e9_inv lin3e20_zone lin3e27_geo lin3e27_merge lin3e27_law lin3e28_cert
 lin3e30_carry lin3e30_e2c lin3e34_tr lin3e35_cst lin3e36_deb lin3e38_up lin3e15_ucls lin3e40_lvg lin3e39_link lin3e39_cyc lin3e39_sz lin3e39_inst
 lin3e41_cyc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section StepF.
Variables (lam kap M K UKv A OG PEt psiE0 cOvv MR B0 PE8 m5 CDv FFc Pcz psiO0 uEcQ ccU : Z) (L6 : N) (PEn : nat) (kc0 jc kk : nat).
Variables (Lf : Z) (h' : nat) (c' lo' : Z).
Variable up : Z -> Z -> list lst -> list lev -> option (N * list lst * list lev).
Local Notation newLv := (lin3e38_up.newLv K).
Local Notation capSb := (lin3e38_up.capSb lam kap M).
Definition plF (r : Z) (rs : list Z) (Gx : N) (ob : option N) : lst :=
  (newLv r rs, L6, Some (Z.to_N (gz Gx + 4 * last (newLv r rs) 0 - K - UKv)), ob).
Definition mgF (r : Z) (rs : list Z) (g : N) : lst :=
  (removelast (newLv r rs), Z.to_N ((A + 1) * last (newLv r rs) 0 + OG), None,
   Some (Z.to_N (Z.of_N g - 4 - (A * last (newLv r rs) 0 + PEt - psiE0) - cOvv))).
Definition carF (r : Z) (rs : list Z) (g gf : N) : option (list Z * Z * Z) :=
  let l := newLv r rs in
  let rl := last l 0 in
  let psiEd := A * rl + PEt in
  let g4 := Z.of_N g - 4 in
  let Yz := psiEd - g4 + PE8 in
  let y := Z.of_N gf - ccU in
  let Psi15 := CDv - 30 * FFc * (psiEd - g4) in
  let EX := Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + g4) + 5 * (2 * FFc + 12 * Pcz + 55) in
  let EB := Psi15 - 15 * psiO0 + 15 * uEcQ in
  if (capSb r rs && (0 <=? Yz) && (2 * Yz <=? m5) && winC PEn kc0 jc kk (Z.to_N Yz mod 4 ^ N.of_nat (S jc)) && (0 <=? y) &&
      (EX mod 15 =? 0) && (EB mod 15 =? 0))%bool
  then Some (removelast l, 6 + EX / 15, y - EB / 15) else None.
Definition linkRF (rs : list Z) (Gx : N) : Z := (15 * Z.of_N Gx + phiG lam kap K UKv A OG PEt psiE0 cOvv CDv FFc psiO0 uEcQ ccU (last rs 0)) / 15.
Definition linkBF (rs : list Z) (Gx : N) : bool :=
  match rs with
  | [] => false
  | _ :: _ =>
    (sh0GB lam kap K UKv A OG PEt CDv FFc Pcz (last rs 0) (Z.of_N Gx) &&
     ((15 * Z.of_N Gx + phiG lam kap K UKv A OG PEt psiE0 cOvv CDv FFc psiO0 uEcQ ccU (last rs 0)) mod 15 =? 0) &&
     (linkRF rs Gx mod mZ h' =? c') && (lo' <=? linkRF rs Gx) &&
     (0 <=? vL (lamNext lam) (kapN lam kap K UKv OG PEt psiE0 cOvv Pcz psiO0 uEcQ ccU Lf) (linkRF rs Gx)))%bool
  end.
Definition topF (X r : Z) : option (N * lst) :=
  if ((0 <=? r) && (Z.max 4100 (MR + 4) <=? r - UKv))%bool then Some (Z.to_N X, ([], L6, Some (Z.to_N (r - UKv)), None)) else None.
Definition upSF (X r : Z) (s : lst) (t : list lst) (zt : list lev) : option (N * lst * list lst * list lev) :=
  match s with
  | (rs, Gx, None, ob) => if capSb r rs then Some (Z.to_N X, plF r rs Gx ob, t, zt) else None
  | (rs, Gx, Some g, None) => if capSb r rs then Some (Z.to_N X, mgF r rs g, t, zt) else None
  | (rs, Gx, Some g, Some gf) =>
    match carF r rs g gf with
    | Some (rs', X3, r3) =>
      match up X3 r3 t zt with
      | Some (Y3, t', zt') =>
        if ((B0 <=? Z.of_N (Y3 - 2)) && match t, t' with [], _ :: _ => linkBF rs' (Y3 - 2)%N | _, _ => true end)%bool
        then Some (Z.to_N X, (rs', (Y3 - 2)%N, None, None), t', zt') else None
      | None => None
      end
    | None => None
    end
  end.
End StepF.
Definition upSP (P : nat) (lam kap M : Z) (kc0 jc kk : nat) (h' : nat) (c' lo' : Z) (up : Z -> Z -> list lst -> list lev -> option (N * list lst * list lev)) :
  Z -> Z -> lst -> list lst -> list lev -> option (N * lst * list lst * list lev) :=
  upSF lam kap M (KR P) (lin3d25_window.UoN P + lin3s6_kd.KdC P) (128 * 4 ^ Z.of_nat P) (OGc (S P) (KR P) true) (PEc (S P) (KR P) true)
      (psi (FE (2 * S P + 2) tE) 0) (Z.of_nat (lin3m2_ahalf.cOv (2 * S P + 2))) (B0of P M)
      (4 * Z.of_nat (2 * S P + 2) + 8) (5 * 4 ^ Z.of_nat (2 * S P + 2)) (CD P) (lin3e16_child.FF (2 * P + 3)) (Z.of_nat (2 * P + 3))
      (psi (FO (2 * (2 * P + 3) + 3) tE) 0)
      (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * P + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * P + 3) + 3)))
      (Z.of_nat (debc (2 * P + 3)) + U16' P) (6 * lin3e0_fastphi.LpF P)%N (2 * S P + 2)%nat kc0 jc kk
      (Z.of_N (LpN (2 * P + 4))) h' c' lo' up.
Definition topP (P : nat) (M : Z) : Z -> Z -> option (N * lst) :=
  topF (lin3d25_window.UoN P + lin3s6_kd.KdC P) (MRof P M) (6 * lin3e0_fastphi.LpF P)%N.
Section StepP.
Variable cl : ucl.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvG cl P h c lam kap lo M ent k0 D0.
Variables (kc0 jc kk : nat) (h' : nat) (c' lo' : Z).
Local Notation A := (128 * 4 ^ Z.of_nat P).
Local Notation L6 := (6 * lin3e0_fastphi.LpF P)%N.
Local Notation K := (KR P).
Local Notation UKv := (lin3d25_window.UoN P + lin3s6_kd.KdC P).
Local Notation OG := (OGc (S P) (KR P) true).
Local Notation PEv := (PEc (S P) (KR P) true).
Local Notation psiE0 := (psi (FE (2 * S P + 2) tE) 0).
Local Notation cOvv := (Z.of_nat (lin3m2_ahalf.cOv (2 * S P + 2))).
Local Notation psiO0 := (psi (FO (2 * (2 * P + 3) + 3) tE) 0).
Local Notation uEcQ := (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * P + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * P + 3) + 3))).
Local Notation ccU := (Z.of_nat (debc (2 * P + 3)) + U16' P).
Local Notation Lf := (Z.of_N (LpN (2 * P + 4))).
Local Notation kapL := (kapN lam kap K UKv OG PEv psiE0 cOvv (Z.of_nat (2 * P + 3)) psiO0 uEcQ ccU Lf).
Local Notation InvL := (lin3e34_tr.InvL P h c lam kap lo M).
Local Notation First := (lin3e34_tr.First h c lam kap lo).
Local Notation capS := (lin3e34_tr.capS lam kap M).
Local Notation newL := (lin3e34_tr.newL P).
Local Notation lvOf := (lin3e34_tr.lvOf P).
Local Notation LinkD := (lin3e41_cyc.LinkD P h c lam kap lo M h' c' lo').
Local Notation First' := (lin3e34_tr.First h' c' (lamNext lam) kapL lo').
Local Notation carP := (carF lam kap M K A OG PEv (4 * Z.of_nat (2 * S P + 2) + 8) (5 * 4 ^ Z.of_nat (2 * S P + 2)) (CD P)
                          (lin3e16_child.FF (2 * P + 3)) (Z.of_nat (2 * P + 3)) psiO0 uEcQ ccU (2 * S P + 2)%nat kc0 jc kk).
Local Notation capSb := (lin3e38_up.capSb lam kap M).
Let HKU : 0 <= K + UKv.
Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HKc))))))))))))). Qed.
Lemma GI_L6a rs Gx g ob : InvL (rs, Gx, Some g, ob) -> Gx = L6.
Proof. intros [_ HG]. cbn [GI] in HG. destruct ob; destruct HG as [E _]; exact E. Qed.
Lemma linkD_first s r2 rs1 : LinkD s r2 -> match rs1 with [] => True | x :: _ => r2 = lamNext lam * x + kapL end -> First' r2 rs1.
Proof. intros (rs0 & Gx0 & _ & _ & HL & _) Hh. exact (link_first P lam kap h' c' lo' rs0 Gx0 r2 rs1 HL Hh). Qed.
Lemma carP_ok X r rs g gf rs' X3 r3 : carP r rs g gf = Some (rs', X3, r3) -> InvL (rs, L6, Some g, Some gf) -> First r rs ->
  capS r rs /\ rs' = removelast (newL r rs) /\
  (exists b3,
     let l := newL r rs in
     let rl := last l 0 in
     let psiEd := A * rl + PEv in
     let y := Z.of_N gf - Z.of_nat (debc (2 * P + 3)) - U16' P in
     let Psi15 := CD P - 30 * lin3e16_child.FF (2 * P + 3) * (psiEd - (Z.of_N g - 4)) in
     15 * (X3 - 6) = Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + (Z.of_N g - 4)) + 5 * (2 * lin3e16_child.FF (2 * P + 3) + 12 * Z.of_nat (2 * P + 3) + 55) /\
     15 * b3 = Psi15 - 15 * psiO0 + 15 * uEcQ /\ r3 = y - b3) /\
  (forall z Y3 z', AscV (Pnx P) X3 r3 z Y3 z' -> B0of P M <= Z.of_N (Y3 - 2) ->
     AscV P X r (lvOf (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf (rs', (Y3 - 2)%N, None, None) :: z') /\
     InvL (rs', (Y3 - 2)%N, None, None) /\ match rs' with [] => True | x :: _ => x = r end).
Proof.
  unfold carF. cbv zeta. intros H HI HF.
  change (lin3e38_up.newLv K r rs) with (newL r rs) in H.
  set (l := newL r rs) in *. set (rl := last l 0) in *.
  set (psiEd := A * rl + PEv) in *. set (g4 := Z.of_N g - 4) in *.
  set (Yz := psiEd - g4 + (4 * Z.of_nat (2 * S P + 2) + 8)) in *. set (y := Z.of_N gf - ccU) in *.
  set (Psi15 := CD P - 30 * lin3e16_child.FF (2 * P + 3) * (psiEd - g4)) in *.
  set (EX := Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + g4) + 5 * (2 * lin3e16_child.FF (2 * P + 3) + 12 * Z.of_nat (2 * P + 3) + 55)) in *.
  set (EB := Psi15 - 15 * psiO0 + 15 * uEcQ) in *.
  match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
  apply andb_prop in Eb as [Eb B7]. apply andb_prop in Eb as [Eb B6]. apply andb_prop in Eb as [Eb B5].
  apply andb_prop in Eb as [Eb B4]. apply andb_prop in Eb as [Eb B3]. apply andb_prop in Eb as [B1 B2].
  apply Z.leb_le in B2, B3, B5. apply Z.eqb_eq in B6, B7.
  assert (E1 : removelast l = rs') by congruence.
  assert (E2 : 6 + EX / 15 = X3) by congruence.
  assert (E3 : y - EB / 15 = r3) by congruence. clear H.
  assert (EXd : 15 * (X3 - 6) = EX).
  { rewrite <- E2. pose proof (Z.div_mod EX 15 ltac:(lia)) as DM. rewrite B6 in DM. clear - DM. lia. }
  assert (EBd : 15 * (EB / 15) = EB).
  { pose proof (Z.div_mod EB 15 ltac:(lia)) as DM. rewrite B7 in DM. clear - DM. lia. }
  pose proof (lin3e38_up.capSb_ok lam kap M r rs B1) as HCap.
  assert (Ey : Z.of_N gf - Z.of_nat (debc (2 * P + 3)) - U16' P = y) by (unfold y; clear; lia).
  split; [exact HCap|]. split; [symmetry; exact E1|]. split.
  - exists (EB / 15). cbv zeta. fold l. fold rl. fold psiEd. fold g4. fold Psi15. fold EX. fold EB. rewrite Ey.
    split; [exact EXd|]. split; [exact EBd|symmetry; exact E3].
  - intros z Y3 z' HN HB.
    assert (HP1 : (1 <= 2 * P + 3)%nat) by lia.
    assert (HU : 0 <= U16' P) by (rewrite U16'_fast; apply hu16c_gen; (clear - HP1;lia)).
    pose proof (lvG_carry cl P h c lam kap lo M ent k0 D0 HKc X r rs g gf z kc0 jc kk Y3 z' HI HF HCap (debB_all _ HP1)) as HA.
    cbv zeta in HA. fold l in HA. fold rl in HA. fold psiEd in HA. fold g4 in HA. rewrite Ey in HA.
    rewrite <- E3 in HN. rewrite <- E1.
    exact (HA B2 B3 B4 B5 HU X3 (EB / 15) EXd EBd HN HB).
Qed.
Variable up : Z -> Z -> list lst -> list lev -> option (N * list lst * list lev).
Variable zU : list lst -> list lev -> list lev.
Variable IU : list lst -> Prop.
Hypothesis HresO : (forall X r s1 t zt, up X r (s1 :: t) zt = None) \/ (kapL + (lamNext lam - 1) * c') mod mZ h' = 0.
Hypothesis Hup : forall X r t zt Y t' zt', up X r t zt = Some (Y, t', zt') -> IU t ->
     match t with [] => True | s1 :: _ => First' r (rsOf s1) end ->
     AscV (Pnx P) X r (zU t zt) Y (zU t' zt') /\ IU t' /\
     match t' with
     | [] => t = []
     | s1' :: _ => Y = Z.to_N X /\ match rsOf s1' with [] => True | x :: _ => x = r end /\ (t = [] -> rsOf s1' = [])
     end.
Definition LK (s : lst) (t : list lst) : Prop :=
  match t with
  | [] => True
  | s1 :: _ => exists r2, LinkD s r2 /\ match rsOf s1 with [] => True | x :: _ => r2 = lamNext lam * x + kapL end
  end.
Local Notation upS := (upSP P lam kap M kc0 jc kk h' c' lo' up).
Theorem upS_ok X r s t zt Y1 s' t' zt' : upS X r s t zt = Some (Y1, s', t', zt') -> InvL s -> First r (rsOf s) -> LK s t -> IU t ->
  AscV P X r (lvOf s :: zU t zt) Y1 (lvOf s' :: zU t' zt') /\ InvL s' /\ LK s' t' /\ IU t' /\ Y1 = Z.to_N X /\
  match rsOf s' with [] => True | x :: _ => x = r end.
Proof.
  unfold upSP, upSF. destruct s as [[[rs Gx] [g|]] [gf|]]; cbn [rsOf fst]; intros H HI HF HLK HIU.
  -
    pose proof (GI_L6a _ _ _ _ HI) as EG. subst Gx.
    destruct (carP r rs g gf) as [[[rs' X3] r3]|] eqn:EC; [|discriminate].
    destruct (up X3 r3 t zt) as [[[Y3 t''] zt'']|] eqn:EU; [|discriminate].
    match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
    assert (E1 : Z.to_N X = Y1) by congruence.
    assert (E2 : (rs', (Y3 - 2)%N, @None N, @None N) = s') by congruence.
    assert (E3 : t'' = t') by congruence. assert (E4 : zt'' = zt') by congruence. clear H. subst Y1 s' t'' zt''.
    apply andb_prop in Eb as [HB0 HBL]. apply Z.leb_le in HB0.
    destruct (carP_ok X r rs g gf rs' X3 r3 EC HI HF) as (HCap & Ers & (b3 & HV) & HAsc). cbv zeta in HV.
    destruct HV as (EXd & EBd & Er3).
    assert (HPre : match t with [] => True | s1 :: _ => First' r3 (rsOf s1) end /\
                   match t with [] => True | s1 :: _ => (kapL + (lamNext lam - 1) * c') mod mZ h' = 0 /\
                                                         exists r2, LinkD (rs, L6, Some g, Some gf) r2 /\ r3 = r2 end).
    { destruct t as [|s1 t1]; [split; exact I|]. destruct HLK as (r2 & LD & Hh).
      destruct HresO as [HN|Hres']; [rewrite HN in EU; discriminate|].
      destruct (linkD_carry cl P h c lam kap lo M ent k0 D0 HKc h' c' lo' Hres' (FF_LfG P) rs L6 g gf r2 r X3 b3 LD HF HCap EXd EBd) as [Enb _].
      assert (E : r3 = r2) by (rewrite Er3; exact Enb). split.
      - rewrite E. exact (linkD_first _ r2 (rsOf s1) LD Hh).
      - split; [exact Hres'|]. exists r2. split; [exact LD|exact E]. }
    destruct HPre as [HPre HLD].
    destruct (Hup X3 r3 t zt Y3 t' zt' EU HIU HPre) as (AU & IU' & HT').
    destruct (HAsc (zU t zt) Y3 (zU t' zt') AU HB0) as (A1 & A2 & A3).
    split; [exact A1|]. split; [exact A2|]. split; [|split; [exact IU'|split; [reflexivity|exact A3]]].
    destruct t' as [|s1' t1']; [exact I|]. destruct HT' as (EY & Hh1 & Hh2). cbn [LK].
    assert (HX3 : 2 <= X3).
    { revert HB0. rewrite EY. unfold B0of. generalize (MRof P M + 4). clear - HKU. intros. lia. }
    destruct t as [|s1 t1].
    +
      destruct (linkGB_ok cl P h c lam kap lo M ent k0 D0 HKc h' c' lo' rs' (Y3 - 2)%N HBL) as [Hne HLI].
      exists (linkR P lam kap rs' (Y3 - 2)%N). split.
      * exact (linkD_0 P h c lam kap lo M h' c' lo' rs' (Y3 - 2)%N _ A2 Hne HLI).
      * rewrite (Hh2 eq_refl). exact I.
    + destruct HLD as (Hres' & r2 & LD & E). clear Er3. subst r3.
      destruct (linkD_carry cl P h c lam kap lo M ent k0 D0 HKc h' c' lo' Hres' (FF_LfG P) rs L6 g gf r2 r X3 b3 LD HF HCap EXd EBd) as [_ Hnx].
      cbv zeta in Hnx. rewrite <- Ers in Hnx. rewrite EY in A2 |- *.
      exists (lamNext lam * r2 + kapL). split; [exact (Hnx HX3 A2)|].
      destruct (rsOf s1') as [|x tl]; [exact I|]. rewrite Hh1. reflexivity.
  -
    pose proof (GI_L6a _ _ _ _ HI) as EG. subst Gx.
    destruct (capSb r rs) eqn:B1; [|discriminate].
    assert (E1 : Z.to_N X = Y1) by congruence.
    assert (E2 : mgS P r rs g = s') by (unfold mgS, lin3e34_tr.newL; unfold mgF, lin3e38_up.newLv in H; congruence).
    assert (E3 : t = t') by congruence. assert (E4 : zt = zt') by congruence. clear H. subst Y1 s' t' zt'.
    pose proof (lin3e38_up.capSb_ok lam kap M r rs B1) as HCap.
    destruct (lvG_merge cl P h c lam kap lo M ent k0 D0 HKc X r rs g (zU t zt) HI HF HCap) as (A1 & A2 & A3).
    split; [exact A1|]. split; [exact A2|]. split; [|split; [exact HIU|split; [reflexivity|exact A3]]].
    destruct t as [|s1 t1]; [exact I|]. destruct HLK as (r2 & LD & Hh). exists r2. split; [|exact Hh].
    exact (linkD_merge P h c lam kap lo M h' c' lo' rs L6 g r2 r LD HF HCap).
  -
    destruct (capSb r rs) eqn:B1; [|discriminate].
    assert (E1 : Z.to_N X = Y1) by congruence.
    assert (E2 : plS P r rs Gx (Some gf) = s') by (unfold plS, lin3e34_tr.newL; unfold plF, lin3e38_up.newLv in H; congruence).
    assert (E3 : t = t') by congruence. assert (E4 : zt = zt') by congruence. clear H. subst Y1 s' t' zt'.
    pose proof (lin3e38_up.capSb_ok lam kap M r rs B1) as HCap.
    destruct (lvG_place cl P h c lam kap lo M ent k0 D0 HKc X r rs Gx (Some gf) (zU t zt) HI HF HCap) as (A1 & A2 & tl & A3).
    split; [exact A1|]. split; [exact A2|]. split; [|split; [exact HIU|split; [reflexivity|]]].
    + destruct t as [|s1 t1]; [exact I|]. destruct HLK as (r2 & LD & Hh). exists r2. split; [|exact Hh].
      exact (linkD_place2 P h c lam kap lo M h' c' lo' rs Gx gf r2 r LD HF HCap).
    + unfold plS. cbn [rsOf fst]. rewrite A3. reflexivity.
  -
    destruct (capSb r rs) eqn:B1; [|discriminate].
    assert (E1 : Z.to_N X = Y1) by congruence.
    assert (E2 : plS P r rs Gx None = s') by (unfold plS, lin3e34_tr.newL; unfold plF, lin3e38_up.newLv in H; congruence).
    assert (E3 : t = t') by congruence. assert (E4 : zt = zt') by congruence. clear H. subst Y1 s' t' zt'.
    pose proof (lin3e38_up.capSb_ok lam kap M r rs B1) as HCap.
    destruct (lvG_place cl P h c lam kap lo M ent k0 D0 HKc X r rs Gx None (zU t zt) HI HF HCap) as (A1 & A2 & tl & A3).
    split; [exact A1|]. split; [exact A2|]. split; [|split; [exact HIU|split; [reflexivity|]]].
    + destruct t as [|s1 t1]; [exact I|]. destruct HLK as (r2 & LD & Hh). exists r2. split; [|exact Hh].
      exact (linkD_place0 P h c lam kap lo M h' c' lo' rs Gx r2 r LD HF HCap).
    + unfold plS. cbn [rsOf fst]. rewrite A3. reflexivity.
Qed.
Lemma topP_ok X r Y1 s' : topP P M X r = Some (Y1, s') ->
  AscV P X r [] Y1 [lvOf s'] /\ InvL s' /\ Y1 = Z.to_N X /\ rsOf s' = [].
Proof.
  unfold topP, topF. destruct ((0 <=? r) && (Z.max 4100 (MRof P M + 4) <=? r - UKv))%bool eqn:Eb; [|discriminate]. intro H.
  assert (E1 : Z.to_N X = Y1) by congruence.
  assert (E2 : (@nil Z, L6, Some (Z.to_N (r - UKv)), @None N) = s') by congruence. clear H. subst Y1 s'.
  apply andb_prop in Eb as [B1 B2]. apply Z.leb_le in B1, B2.
  destruct (lvG_top cl P h c lam kap lo M ent k0 D0 HKc X r B1 B2) as [A1 A2].
  split; [exact A1|]. split; [exact A2|]. split; reflexivity.
Qed.
End StepP.
Record ldat : Type := mkLd { dcl : ucl; dP : nat; dh : nat; dc : Z; dlam : Z; dkap : Z; dlo : Z; dM : Z; dent : bool; dk0 : nat; dD0 : Z;
                             dkc : nat; djc : nat; dkk : nat }.
Definition LvD (d : ldat) : Prop := LvG (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d).
Definition ChD (d d1 : ldat) : Prop :=
  dP d1 = Pnx (dP d) /\ dlam d1 = lamNext (dlam d) /\ dkap d1 = kapNL (dlam d) (dkap d) (dP d) /\
  (dkap d1 + (dlam d1 - 1) * dc d1) mod mZ (dh d1) = 0.
Fixpoint TowD (ds : list ldat) : Prop :=
  match ds with
  | [] => True
  | d :: ds' => LvD d /\ match ds' with [] => True | d1 :: _ => ChD d d1 end /\ TowD ds'
  end.
Definition nxh (ds : list ldat) : nat := match ds with d1 :: _ => dh d1 | [] => O end.
Definition nxc (ds : list ldat) : Z := match ds with d1 :: _ => dc d1 | [] => 0 end.
Definition nxlo (ds : list ldat) : Z := match ds with d1 :: _ => dlo d1 | [] => 0 end.
Definition upSd (d : ldat) (ds' : list ldat) := upSP (dP d) (dlam d) (dkap d) (dM d) (dkc d) (djc d) (dkk d) (nxh ds') (nxc ds') (nxlo ds').
Section Tower.
Variable top : Z -> Z -> list lev -> option (N * list lev).
Fixpoint upT (ds : list ldat) (X r : Z) (ss : list lst) (zt : list lev) : option (N * list lst * list lev) :=
  match ds with
  | [] => match ss with
          | [] => match top X r zt with Some (Y, zt') => Some (Y, [], zt') | None => None end
          | _ :: _ => None
          end
  | d :: ds' =>
    match ss with
    | [] => match zt with
            | [] => match topP (dP d) (dM d) X r with Some (Y, s) => Some (Y, [s], []) | None => None end
            | _ :: _ => None
            end
    | s :: t => match upSd d ds' (upT ds') X r s t zt with Some (Y, s', t', zt') => Some (Y, s' :: t', zt') | None => None end
    end
  end.
Fixpoint zoneT (ds : list ldat) (ss : list lst) (zt : list lev) : list lev :=
  match ds, ss with
  | d :: ds', s :: t => lvOf (dP d) s :: zoneT ds' t zt
  | _, _ => zt
  end.
Fixpoint ptop (P0 : nat) (ds : list ldat) : nat := match ds with [] => P0 | d :: ds' => ptop (Pnx (dP d)) ds' end.
Definition InvLd (d : ldat) : lst -> Prop := InvL (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d).
Definition Firstd (d : ldat) : Z -> list Z -> Prop := First (dh d) (dc d) (dlam d) (dkap d) (dlo d).
Definition LKd (d : ldat) (ds' : list ldat) : lst -> list lst -> Prop :=
  LK (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (nxh ds') (nxc ds') (nxlo ds').
Fixpoint TInv (ds : list ldat) (ss : list lst) {struct ss} : Prop :=
  match ss with
  | [] => True
  | s :: t =>
    match ds with
    | [] => False
    | d :: ds' => InvLd d s /\ LKd d ds' s t /\ TInv ds' t
    end
  end.
Theorem upT_ok : forall ds P0, TowD ds -> match ds with [] => True | d :: _ => dP d = P0 end ->
  (forall X r z Y z', top X r z = Some (Y, z') -> AscV (ptop P0 ds) X r z Y z') ->
  forall X r ss zt Y1 ss' zt', upT ds X r ss zt = Some (Y1, ss', zt') -> TInv ds ss ->
  match ss, ds with s :: _, d :: _ => Firstd d r (rsOf s) | _, _ => True end ->
  AscV P0 X r (zoneT ds ss zt) Y1 (zoneT ds ss' zt') /\ TInv ds ss' /\
  match ss' with
  | [] => ss = [] /\ ds = []
  | s' :: _ => Y1 = Z.to_N X /\ match rsOf s' with [] => True | x :: _ => x = r end /\ (ss = [] -> rsOf s' = [])
  end.
Proof.
  induction ds as [|d ds' IH]; intros P0 HTw HP0 Htop X r ss zt Y1 ss' zt' H HT HF.
  -
    cbn [upT] in H. destruct ss as [|s t]; [|discriminate]. destruct (top X r zt) as [[Y z']|] eqn:ET; [|discriminate].
    assert (E1 : Y = Y1) by congruence. assert (E2 : @nil lst = ss') by congruence. assert (E3 : z' = zt') by congruence.
    clear H. subst Y ss' z'. cbn [ptop] in Htop. cbn [zoneT].
    split; [exact (Htop X r zt Y1 zt' ET)|]. split; [exact I|]. split; reflexivity.
  - destruct HTw as (HLv & HCh & HTw'). unfold LvD in HLv. subst P0. cbn [ptop] in Htop.
    assert (HP1 : match ds' with [] => True | d1 :: _ => dP d1 = Pnx (dP d) end).
    { destruct ds' as [|d1 ds'']; [exact I|exact (proj1 HCh)]. }
    specialize (IH (Pnx (dP d)) HTw' HP1 Htop).
    destruct ss as [|s t].
    +
      cbn [upT] in H. destruct zt as [|z0 zt0]; [|discriminate].
      destruct (topP (dP d) (dM d) X r) as [[Y s']|] eqn:ET; [|discriminate].
      assert (E1 : Y = Y1) by congruence. assert (E2 : [s'] = ss') by congruence. assert (E3 : @nil lev = zt') by congruence.
      clear H. subst Y ss' zt'.
      destruct (topP_ok (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) HLv X r Y1 s' ET) as (A1 & A2 & A3 & A4).
      split; [|split].
      * cbn [zoneT]. destruct ds'; exact A1.
      * cbn [TInv]. split; [exact A2|]. split; [exact I|]. exact I.
      * split; [exact A3|]. rewrite A4. split; [exact I|]. intros _. reflexivity.
    + cbn [upT] in H. destruct (upSd d ds' (upT ds') X r s t zt) as [[[[Y s'] t'] z']|] eqn:ES; [|discriminate].
      assert (E1 : Y = Y1) by congruence. assert (E2 : s' :: t' = ss') by congruence. assert (E3 : z' = zt') by congruence.
      clear H. subst Y ss' z'.
      cbn [TInv] in HT. destruct HT as (HI & HLK & HTt). unfold upSd in ES. unfold InvLd in HI. unfold LKd in HLK. unfold Firstd in HF.
      assert (HresO : (forall X r s1 t zt, upT ds' X r (s1 :: t) zt = None) \/
                      (kapNL (dlam d) (dkap d) (dP d) + (lamNext (dlam d) - 1) * nxc ds') mod mZ (nxh ds') = 0).
      { destruct ds' as [|d1 ds'']; [left; reflexivity|]. right. destruct HCh as (C1 & C2 & C3 & C4). cbn [nxh nxc].
        rewrite <- C2, <- C3. exact C4. }
      assert (HU : forall X r t zt Y t' zt', upT ds' X r t zt = Some (Y, t', zt') -> TInv ds' t ->
         match t with [] => True | s1 :: _ => First (nxh ds') (nxc ds') (lamNext (dlam d)) (kapNL (dlam d) (dkap d) (dP d)) (nxlo ds') r (rsOf s1) end ->
         AscV (Pnx (dP d)) X r (zoneT ds' t zt) Y (zoneT ds' t' zt') /\ TInv ds' t' /\
         match t' with
         | [] => t = []
         | s1' :: _ => Y = Z.to_N X /\ match rsOf s1' with [] => True | x :: _ => x = r end /\ (t = [] -> rsOf s1' = [])
         end).
      { intros X0 r0 t0 zt0 Y0 t0' zt0' HU0 HT0 HF0.
        assert (HF0' : match t0, ds' with s0 :: _, d0 :: _ => Firstd d0 r0 (rsOf s0) | _, _ => True end).
        { destruct t0 as [|s0 t00]; [exact I|]. destruct ds' as [|d1 ds'']; [exact I|].
          destruct HCh as (C1 & C2 & C3 & C4). cbn [nxh nxc nxlo] in HF0. rewrite <- C2, <- C3 in HF0. exact HF0. }
        destruct (IH X0 r0 t0 zt0 Y0 t0' zt0' HU0 HT0 HF0') as (B1 & B2 & B3).
        split; [exact B1|]. split; [exact B2|]. destruct t0' as [|s1' t1']; [exact (proj1 B3)|exact B3]. }
      destruct (upS_ok (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d) (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) HLv (dkc d) (djc d) (dkk d)
                  (nxh ds') (nxc ds') (nxlo ds') (upT ds') (zoneT ds') (TInv ds') HresO HU X r s t zt Y1 s' t' zt' ES HI HF HLK HTt)
        as (A1 & A2 & A3 & A4 & A5 & A6).
      split; [exact A1|]. split.
      * cbn [TInv]. split; [exact A2|]. split; [exact A3|exact A4].
      * split; [exact A5|]. split; [exact A6|]. intro E. discriminate E.
Qed.
End Tower.
