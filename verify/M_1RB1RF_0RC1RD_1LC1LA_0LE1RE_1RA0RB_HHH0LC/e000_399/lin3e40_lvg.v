From BusyCoq Require BB62.
From L3 Require lin3d25_window lin3e0_fastphi lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_inv2 lin3e11_inv lin3e16_child lin3e18_geo lin3e19_cert lin3e20_zone lin3e27_merge lin3e27_law lin3e28_merge lin3e28_cert lin3e30_carry lin3e32_lv2 lin3e27_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e38_up lin3e15_ucls lin3e15_cross lin3e15_inst lin3e40_cross.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition ClsOb (cl : ucl) : Prop := uOK cl = true /\ URun cl /\ (ue cl <= 100)%N.
Definition LandOb (cl : ucl) (P h : nat) (c lo M : Z) : Prop :=
  forall r, r mod mZ h = c -> lo <= r <= M -> LandG cl P (Z.to_N r).
Definition LvG (cl : ucl) (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z) : Prop :=
  (2 <= P)%nat /\ 2 <= lam /\ ClsOb cl /\ 0 <= lo /\
  LandOb cl P h c lo M /\ (forall r, lo <= r <= M -> 4100 <= KR P + 4 - 3 * r) /\
  D0 = 2 * 4 ^ Z.of_nat (S P) - (KR P + Cw (S P) true) + Z.of_N (6 * LpN P - 6) /\
  mwin ent P k0 h (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true /\
  psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P))
    + 96 + 4 ^ Z.of_nat P - D0 < KR P /\
  0 <= D0 /\ D0 + 4 * M <= 4 ^ Z.of_nat P /\
  KR P + (lin3d25_window.UoN P + lin3s6_kd.KdC P) + 4104 <= OGc (S P) (KR P) true /\
  0 <= KR P + (lin3d25_window.UoN P + lin3s6_kd.KdC P) /\ 0 <= lin3d25_window.UoN P + lin3s6_kd.KdC P /\
  (4096 <= 6 * lin3e0_fastphi.LpF P)%N.
Lemma ClsOb_cfz : ClsOb ucfz.
Proof. split; [vm_compute; reflexivity|]. split; [exact ucfz_run|]. vm_compute. discriminate. Qed.
Theorem LvK_LvG P h c lam kap lo M ent k0 D0 : LvK P h c lam kap lo M ent k0 D0 -> LvG ucfz P h c lam kap lo M ent k0 D0.
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6 & H7). split; [exact H1|]. split; [exact H2|]. split; [exact ClsOb_cfz|].
  split; [exact H4|]. split; [|split; [exact H6|exact H7]].
  intros r Hr Hb. assert (H0 : 0 <= r) by (clear - H4 Hb; lia).
  apply LandP2_G. apply (Wok2_land P h c); [exact H3|rewrite Z2N.id by exact H0; exact Hr|rewrite Z2N.id by exact H0; exact (H5 r Hb)].
Qed.
Theorem LandOb_W cl P h c lo M : WokG (AP P) cl P h c = true -> 0 <= lo -> (forall r, lo <= r <= M -> RangeZG cl P r) ->
  LandOb cl P h c lo M.
Proof.
  intros HW Hlo Hrng r Hr Hb. assert (H0 : 0 <= r) by (clear - Hlo Hb; lia).
  apply (WokG_land cl P h c); [exact HW|rewrite Z2N.id by exact H0; exact Hr|rewrite Z2N.id by exact H0; exact (Hrng r Hb)].
Qed.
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
Lemma CrU_step rz G2 Gs : rz mod mZ h = c -> lo <= rz <= M -> (4096 <= G2)%N ->
  CrossG [cl] P (gz G2 + 4 * rz - KR P) Gs -> CrossG [cl] P rz (G2 :: Gs).
Proof.
  intros Hr Hb HG HC. cbn [CrossG]. assert (H0 : 0 <= rz) by (clear - Hb Hlo0; lia).
  split; [exact H0|]. split; [|split; assumption].
  exists cl. split; [left; reflexivity|exact (HLand rz Hr Hb)].
Qed.
Lemma A_nonnegG : 0 <= A.
Proof. unfold A. assert (0 <= 4 ^ Z.of_nat P) by (apply Z.pow_nonneg; lia). lia. Qed.
Lemma crossG_core rs r Gx : TrGL h c lam kap lo M rs -> First r rs -> capS r rs -> (4096 <= Gx)%N ->
  let l := newL r rs in
  CrossG [cl] P r (gapsOf P rs ++ [Gx]) /\ TrGL h c lam kap lo M l /\ length l = S (length rs) /\
  trR K r (map gz (gapsOf P rs)) = l /\
  rAt K r (map gz (gapsOf P rs)) = last l 0 /\ last l 0 mod mZ h = c /\ lo <= last l 0 <= M /\
  removelast (trR K r (map gz (gapsOf P rs ++ [Gx]))) = l /\
  rAt K r (map gz (gapsOf P rs ++ [Gx])) = gz Gx + 4 * last l 0 - K /\
  (exists tl, l = r :: tl).
Proof.
  intros HT (Hr & Hlo & Haff) Hcap HGx l.
  pose proof (e27_trail_next1 P h c lam kap lo M Hlam (CrossG [cl] P) (fun _ => I) CrU_step Hgap rs r Gx HT Hr Haff Hlo Hcap HGx)
    as (C1 & C2 & C3 & _).
  assert (EG : map gz (gapsOf P rs) = map (gOut K) rs).
  { apply (gzL_gapsOf P h c lam kap lo M Hgap). destruct HT as (_ & H2 & _). exact H2. }
  fold K in C2, C3. rewrite EG in C2, C3. change (trR K r (map (gOut K) rs)) with l in C2, C3.
  assert (Hne : l <> []) by (intro E; rewrite E in C3; discriminate).
  destruct C2 as (T1 & T2 & T3 & T4).
  assert (EL : rAt K r (map gz (gapsOf P rs)) = last l 0) by (rewrite EG; unfold l, lin3e34_tr.newL; symmetry; apply trR_last).
  split; [exact C1|]. split; [exact (conj T1 (conj T2 (conj T3 T4)))|]. split; [exact C3|].
  split; [rewrite EG; reflexivity|]. split; [exact EL|].
  split; [exact (Forall_last_ne _ 0 l T1 Hne)|]. split; [exact (Forall_last_ne _ 0 l T2 Hne)|].
  split; [rewrite map_app; cbn [map]; rewrite lin3e11_inv.trR_snoc, EG; reflexivity|].
  split; [rewrite map_app; cbn [map]; rewrite lin3e32_lv2.rAt_snoc, EL; reflexivity|].
  unfold l, lin3e34_tr.newL. apply trR_hd.
Qed.
Theorem lvG_place X r rs Gx ob z : InvL (rs, Gx, None, ob) -> First r rs -> capS r rs ->
  let l := newL r rs in
  let g' := Z.to_N (gz Gx + 4 * last l 0 - K - UKv) in
  AscV P X r (lvOf (rs, Gx, None, ob) :: z) (Z.to_N X) (lvOf (l, L6, Some g', ob) :: z) /\
  InvL (l, L6, Some g', ob) /\ (exists tl, l = r :: tl).
Proof.
  intros [HT HG] HF HC l g'. cbn [fst] in HT.
  assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  assert (HGx : K + UKv + 4104 <= Z.of_N Gx).
  { cbn [lin3e34_tr.GI] in HG. fold K UKv MR in HG. destruct ob; [exact HG|]. revert HG. unfold B0, B0of. fold K UKv MR. generalize (MR + 4), K, UKv. clear. intros. lia. }
  assert (HGx4 : (4096 <= Gx)%N) by (clear - HGx HKU; lia).
  destruct (crossG_core rs r Gx HT HF HC HGx4) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10). fold l in C2, C3, C4, C5, C6, C7, C8, C9, C10.
  assert (Hl0 : 0 <= last l 0) by (clear - C7 Hlo0; lia).
  pose proof (ascV_placeG cl P X r (gapsOf P rs ++ [Gx]) ob z Hok Hrun He4 HP1 C1) as HA. cbv zeta in HA.
  fold K in HA. rewrite C8, C9 in HA. rewrite <- (KR_KU P HP1) in HA. fold K UKv in HA.
  assert (Hre : 0 <= gz Gx + 4 * last l 0 - K - UKv) by (unfold gz; clear - HGx Hl0; lia).
  split; [|split; [|exact C10]].
  - exact (HA ltac:(clear - Hre HUK; lia) Hre).
  - split; [exact C2|]. cbn [lin3e34_tr.GI]. fold K UKv MR. unfold g'.
    destruct ob as [gf|]; (split; [reflexivity|]).
    + rewrite <- (Z2N.id _ Hre) in Hre. unfold gz in *. clear - HGx Hl0. lia.
    + cbn [lin3e34_tr.GI] in HG. fold K UKv MR in HG. unfold B0, B0of in HG. fold K UKv MR in HG. unfold gz. revert HG. generalize (MR + 4). clear - Hl0. intros. lia.
Qed.
Theorem lvG_merge X r rs g z : InvL (rs, L6, Some g, None) -> First r rs -> capS r rs ->
  let l := newL r rs in
  let rl := last l 0 in
  let own := Z.to_N ((A + 1) * rl + OG) in
  let gB := Z.to_N (Z.of_N g - 4 - (A * rl + PEv - psi (FE PE tE) 0) - Z.of_nat (cOv PE)) in
  AscV P X r (lvOf (rs, L6, Some g, None) :: z) (Z.to_N X) (lvOf (removelast l, own, None, Some gB) :: z) /\
  InvL (removelast l, own, None, Some gB) /\ match removelast l with [] => True | x :: _ => x = r end.
Proof.
  intros [HT HG] HF HC l rl own gB. cbn [fst] in HT. cbn [lin3e34_tr.GI] in HG. fold K UKv MR in HG. destruct HG as (_ & Hg & Hroom).
  destruct (crossG_core rs r L6 HT HF HC HL6) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _ & _ & tl & C10). fold l in C2, C3, C4, C5, C6, C7, C10.
  fold rl in C5, C6, C7.
  assert (Hl0 : 0 <= rl) by (clear - C7 Hlo0; lia).
  pose proof A_nonnegG as HA0.
  assert (HArl : A * rl <= A * M) by (apply Z.mul_le_mono_nonneg_l; [exact HA0|exact (proj2 C7)]).
  assert (HArl0 : 0 <= A * rl) by (apply Z.mul_nonneg_nonneg; assumption).
  pose proof (ascV_mergeG cl Hok Hrun He P HP ent k0 h c K D0 eq_refl HD Hwin Hhbc X r (gapsOf P rs) g z C1) as HA. cbv zeta in HA.
  rewrite C4, C5 in HA. fold A q PE OG PEv in HA. fold rl in HA.
  assert (B1 : 0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P) by (clear - HD0 Hl0 HMb C7; lia).
  assert (B2 : 0 <= (A + 1) * rl + OG) by (clear - HArl0 Hl0 HOG HKU; lia).
  assert (B3 : A * rl + PEv - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4).
  { revert Hroom HArl. unfold MR, MRof. fold A q K PE PEv. generalize (A * rl), (A * M), (psi (FE PE tE) 0), (cOv PE), PEv. clear. intros. lia. }
  split; [exact (HA B1 C6 Hg B2 B3)|]. split.
  - split; [cbn [fst]; rewrite removelast_firstn_len; apply TrGL_firstn; exact C2|].
    cbn [lin3e34_tr.GI]. fold K UKv MR. unfold own. rewrite (Z2N.id _ B2). clear - HArl0 Hl0 HOG. lia.
  - rewrite C10. apply hd_removelast.
Qed.
Theorem lvG_carry X r rs g gf z (kc0 jc kk : nat) Y1 z' : InvL (rs, L6, Some g, Some gf) -> First r rs -> capS r rs ->
  debB Pc = true ->
  let l := newL r rs in
  let rl := last l 0 in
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
  AscV P X r (lvOf (rs, L6, Some g, Some gf) :: z) (Z.to_N X) (lvOf (removelast l, (Y1 - 2)%N, None, None) :: z') /\
  InvL (removelast l, (Y1 - 2)%N, None, None) /\ match removelast l with [] => True | x :: _ => x = r end.
Proof.
  intros [HT HG] HF HC Hdebc l rl psiEd Yz HY0 HY5 HWc y Hy HU Psi15 X2 b2 EX2 Eb2 HAV HB.
  cbn [fst] in HT. cbn [lin3e34_tr.GI] in HG. fold K UKv MR in HG. destruct HG as (_ & Hg).
  destruct (crossG_core rs r L6 HT HF HC HL6) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _ & _ & tl & C10). fold l in C2, C3, C4, C5, C6, C7, C10.
  fold rl in C5, C6, C7.
  assert (Hl0 : 0 <= rl) by (clear - C7 Hlo0; lia).
  assert (B1 : 0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P) by (clear - HD0 Hl0 HMb C7; lia).
  assert (HY1 : (2 <= Y1)%N).
  { revert HB. unfold B0, B0of. fold K UKv MR. generalize (MR + 4). clear - HKU. intros. lia. }
  pose proof (ascV_carryG cl Hok Hrun He P HP ent k0 h c K D0 eq_refl HD Hwin Hhbc X r (gapsOf P rs) g gf z kc0 jc kk Y1 z' C1) as HA.
  cbv zeta in HA. rewrite C4, C5 in HA. fold A q PE Pc P' OG PEv in HA. fold rl in HA. fold psiEd in HA. fold Yz y Psi15 in HA.
  split; [exact (HA B1 C6 Hg Hdebc HY0 HY5 HWc Hy HU X2 b2 EX2 Eb2 HAV HY1)|]. split.
  - split; [cbn [fst]; rewrite removelast_firstn_len; apply TrGL_firstn; exact C2|]. exact HB.
  - rewrite C10. apply hd_removelast.
Qed.
Theorem lvG_top X r : 0 <= r -> Z.max 4100 (MR + 4) <= r - UKv ->
  let g' := Z.to_N (r - UKv) in
  AscV P X r [] (Z.to_N X) [lvOf ([], L6, Some g', None)] /\ InvL ([], L6, Some g', None).
Proof.
  intros Hr Hg g'. assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  split.
  - exact (ascV_nil P X r HP1 ltac:(fold UKv; clear - Hg; lia) Hr).
  - split; [apply TrGL_nil|]. cbn [lin3e34_tr.GI]. fold K UKv MR. split; [reflexivity|]. unfold g'. revert Hg. generalize (MR + 4). clear. intros. lia.
Qed.
End LvGI.
Section UpG.
Variable cl : ucl.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvG cl P h c lam kap lo M ent k0 D0.
Variables (K UKv A OG PEt psiE0 cOvv MR B0 PE8 m5 CDv FFc Pcz psiO0 uEcQ ccU : Z) (L6 : N) (PEn : nat).
Hypothesis EK : K = KR P.
Hypothesis EUK : UKv = lin3d25_window.UoN P + lin3s6_kd.KdC P.
Hypothesis EA : A = 128 * 4 ^ Z.of_nat P.
Hypothesis EOG : OG = OGc (S P) (KR P) true.
Hypothesis EPEt : PEt = PEc (S P) (KR P) true.
Hypothesis EpsiE : psiE0 = psi (FE (2 * S P + 2) tE) 0.
Hypothesis EcOv : cOvv = Z.of_nat (lin3m2_ahalf.cOv (2 * S P + 2)).
Hypothesis EMR : MR = MRof P M.
Hypothesis EB0 : B0 = B0of P M.
Hypothesis EL6 : L6 = (6 * lin3e0_fastphi.LpF P)%N.
Hypothesis EPEn : PEn = (2 * S P + 2)%nat.
Hypothesis EPE8 : PE8 = 4 * Z.of_nat (2 * S P + 2) + 8.
Hypothesis Em5 : m5 = 5 * 4 ^ Z.of_nat (2 * S P + 2).
Hypothesis ECD : CDv = CD P.
Hypothesis EFF : FFc = FF (2 * P + 3).
Hypothesis EPcz : Pcz = Z.of_nat (2 * P + 3).
Hypothesis EpsiO : psiO0 = psi (FO (2 * (2 * P + 3) + 3) tE) 0.
Hypothesis EuE : uEcQ = Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * P + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * P + 3) + 3)).
Hypothesis EccU : ccU = Z.of_nat (debc (2 * P + 3)) + U16' P.
Hypothesis Hdeb : debB (2 * P + 3) = true.
Hypothesis HU16 : 0 <= U16' P.
Variable up : Z -> Z -> list lev -> option (N * list lev).
Hypothesis up_ok : forall X r z Y1 z', up X r z = Some (Y1, z') -> AscV (Pnx P) X r z Y1 z'.
Variables kc0 jc kk : nat.
Local Notation upL := (lin3e38_up.upL lam kap M K UKv A OG PEt psiE0 cOvv MR B0 PE8 m5 CDv FFc Pcz psiO0 uEcQ ccU L6 PEn up kc0 jc kk).
Local Notation capSb := (lin3e38_up.capSb lam kap M).
Local Notation newLv := (lin3e38_up.newLv K).
Local Notation zoneOf := (lin3e38_up.zoneOf P).
Local Notation PreZ := (lin3e38_up.PreZ P h c lam kap lo M).
Local Notation capSb_ok := (lin3e38_up.capSb_ok lam kap M).
Local Notation newLv_eq := (lin3e38_up.newLv_eq P K EK).
Theorem upG_ok X r lv z3 Y1 lv' z3' : upL X r lv z3 = Some (Y1, lv', z3') -> PreZ r lv ->
  AscV P X r (zoneOf lv z3) Y1 (zoneOf (Some lv') z3') /\ InvL P h c lam kap lo M lv' /\
  match rsOf lv' with [] => True | x :: _ => x = r end.
Proof.
  unfold lin3e38_up.upL. destruct lv as [[[[rs Gx] oa] ob]|].
  - intros H [HI HF]. cbn [rsOf fst] in HF. destruct oa as [g|].
    + assert (EGx : Gx = L6).
      { destruct HI as [_ HG]. cbn [GI] in HG. rewrite EL6. destruct ob; destruct HG as [E _]; exact E. }
      subst Gx. destruct ob as [gf|].
      *
        cbv zeta in H.
        set (l := newLv r rs) in *. set (rl := last l 0) in *.
        set (psiEd := A * rl + PEt) in *. set (g4 := Z.of_N g - 4) in *.
        set (Yz := psiEd - g4 + PE8) in *. set (y := Z.of_N gf - ccU) in *.
        set (Psi15 := CDv - 30 * FFc * (psiEd - g4)) in *.
        set (EX := Psi15 + 15 * ((A + 1) * rl + OG - 3 - psiEd + g4) + 5 * (2 * FFc + 12 * Pcz + 55)) in *.
        set (EB := Psi15 - 15 * psiO0 + 15 * uEcQ) in *.
        set (X3 := 6 + EX / 15) in *. set (b3 := EB / 15) in *.
        match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
        destruct (up X3 (y - b3) z3) as [[Y3 z3'']|] eqn:EU; [|discriminate].
        destruct (B0 <=? Z.of_N (Y3 - 2)) eqn:EB0'; [|discriminate]. apply Z.leb_le in EB0'.
        apply andb_prop in Eb as [Eb B7]. apply andb_prop in Eb as [Eb B6]. apply andb_prop in Eb as [Eb B5].
        apply andb_prop in Eb as [Eb B4]. apply andb_prop in Eb as [Eb B3]. apply andb_prop in Eb as [B1 B2].
        apply Z.leb_le in B2, B3, B5. apply Z.eqb_eq in B6, B7.
        assert (E1 : Z.to_N X = Y1) by congruence.
        assert (E2 : (removelast l, (Y3 - 2)%N, @None N, @None N) = lv') by congruence.
        assert (E3 : z3'' = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
        assert (EXd : 15 * (X3 - 6) = EX).
        { unfold X3. pose proof (Z.div_mod EX 15 ltac:(lia)) as DM. rewrite B6 in DM. clear - DM. lia. }
        assert (EBd : 15 * b3 = EB).
        { unfold b3. pose proof (Z.div_mod EB 15 ltac:(lia)) as DM. rewrite B7 in DM. clear - DM. lia. }
        pose proof (up_ok _ _ _ _ _ EU) as HN.
        rewrite EL6 in HI.
        pose proof (lvG_carry cl P h c lam kap lo M ent k0 D0 HKc X r rs g gf z3 kc0 jc kk Y3 z3'' HI HF (capSb_ok r rs B1) Hdeb) as HA.
        cbv zeta in HA. rewrite <- newLv_eq in HA. fold l in HA. fold rl in HA.
        rewrite <- EA, <- EOG, <- EPEt, <- EPE8, <- Em5, <- ECD, <- EFF, <- EPcz, <- EpsiO, <- EuE, <- EPEn, <- EB0, <- EL6 in HA.
        fold psiEd g4 Yz Psi15 in HA.
        assert (Ey : Z.of_N gf - Z.of_nat (debc (2 * P + 3)) - U16' P = y) by (unfold y; rewrite EccU; clear; lia).
        rewrite Ey in HA.
        destruct (HA B2 B3 B4 B5 HU16 X3 b3 EXd EBd HN EB0') as (A1 & A2' & A3).
        split; [exact A1|]. split; [exact A2'|exact A3].
      *
        cbv zeta in H. destruct (capSb r rs) eqn:B1; [|discriminate].
        assert (E1 : Z.to_N X = Y1) by congruence.
        assert (E2 : (removelast (newLv r rs), Z.to_N ((A + 1) * last (newLv r rs) 0 + OG), @None N,
                      Some (Z.to_N (Z.of_N g - 4 - (A * last (newLv r rs) 0 + PEt - psiE0) - cOvv))) = lv') by congruence.
        assert (E3 : z3 = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
        rewrite EL6 in HI.
        pose proof (lvG_merge cl P h c lam kap lo M ent k0 D0 HKc X r rs g z3 HI HF (capSb_ok r rs B1)) as HA.
        cbv zeta in HA. rewrite <- newLv_eq in HA.
        rewrite <- EA, <- EOG, <- EPEt, <- EpsiE, <- EcOv, <- EL6 in HA.
        destruct HA as (A1 & A2' & A3). split; [exact A1|]. split; [exact A2'|exact A3].
    +
      cbv zeta in H. destruct (capSb r rs) eqn:B1; [|discriminate].
      assert (E1 : Z.to_N X = Y1) by congruence.
      assert (E2 : (newLv r rs, L6, Some (Z.to_N (gz Gx + 4 * last (newLv r rs) 0 - K - UKv)), ob) = lv') by congruence.
      assert (E3 : z3 = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
      pose proof (lvG_place cl P h c lam kap lo M ent k0 D0 HKc X r rs Gx ob z3 HI HF (capSb_ok r rs B1)) as HA.
      cbv zeta in HA. rewrite <- newLv_eq in HA. rewrite <- EK, <- EUK, <- EL6 in HA.
      destruct HA as (A1 & A2' & tl & A3). split; [exact A1|]. split; [exact A2'|].
      cbn [rsOf fst]. rewrite A3. reflexivity.
  -
    intros H _. destruct z3; [|discriminate].
    destruct ((0 <=? r) && (Z.max 4100 (MR + 4) <=? r - UKv))%bool eqn:Eb; [|discriminate].
    assert (E1 : Z.to_N X = Y1) by congruence.
    assert (E2 : (@nil Z, L6, Some (Z.to_N (r - UKv)), @None N) = lv') by congruence.
    assert (E3 : @nil lev = z3') by congruence. clear H. rewrite <- E1, <- E2, <- E3.
    apply andb_prop in Eb as [B1 B2]. apply Z.leb_le in B1, B2. rewrite EMR, EUK in B2.
    pose proof (lvG_top cl P h c lam kap lo M ent k0 D0 HKc X r B1 B2) as HA. cbv zeta in HA.
    rewrite <- EUK, <- EL6 in HA. destruct HA as [A1 A2'].
    split; [exact A1|]. split; [exact A2'|exact I].
Qed.
End UpG.
