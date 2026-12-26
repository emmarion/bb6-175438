From BusyCoq Require BB62.
From L3 Require lin3d25_window lin3e0_fastphi lin3s3_fdesc lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_inv2 lin3e11_inv lin3e16_child lin3e18_geo lin3e19_cert lin3e20_zone lin3e27_geo lin3e27_merge lin3e27_law lin3e27_cert lin3e28_merge lin3e28_cert lin3e30_carry lin3e30_lv2 lin3e32_lv2 lin3e27_inv.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma Forall_last_ne {A} (Q : A -> Prop) (d : A) : forall l, Forall Q l -> l <> [] -> Q (last l d).
Proof.
  induction l as [|x l IH]; intros H Hne; [congruence|]. destruct l as [|y l]; [exact (Forall_inv H)|].
  change (last (x :: y :: l) d) with (last (y :: l) d). apply IH; [exact (Forall_inv_tail H)|discriminate].
Qed.
Lemma capS_anti lam C V V' (j j' : nat) : 2 <= lam -> 0 <= V' <= V -> (j' <= j)%nat ->
  muL lam ^ Z.of_nat j * V <= lam ^ Z.of_nat j * C -> muL lam ^ Z.of_nat j' * V' <= lam ^ Z.of_nat j' * C.
Proof. intros Hl HV Hj H. exact (capL_anti lam C V V' j j' Hl HV Hj H). Qed.
Definition lst : Type := (list Z * N * option N * option N)%type.
Definition MRof (P : nat) (M : Z) : Z :=
  128 * 4 ^ Z.of_nat P * M + PEc (S P) (KR P) true - psi (FE (2 * S P + 2) tE) 0 + Z.of_nat (cOv (2 * S P + 2)).
Definition LvK (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z) : Prop :=
  (2 <= P)%nat /\ 2 <= lam /\ Wok2 P h c = true /\ 0 <= lo /\
  (forall r, lo <= r <= M -> RangeZ2 P r) /\ (forall r, lo <= r <= M -> 4100 <= KR P + 4 - 3 * r) /\
  D0 = 2 * 4 ^ Z.of_nat (S P) - (KR P + Cw (S P) true) + Z.of_N (6 * LpN P - 6) /\
  mwin ent P k0 h (Z.to_N ((D0 + 4 * c) mod 4 ^ Z.of_nat (S (S h)))) = true /\
  psi (FO (S P) tE) (LpN (S P) + 1) - psi (FO (S P) tE) 0 + Z.of_nat (lin3s3_fdesc.usedEndF (S P) t1) + Z.of_nat (cQ (S P))
    + 96 + 4 ^ Z.of_nat P - D0 < KR P /\
  0 <= D0 /\ D0 + 4 * M <= 4 ^ Z.of_nat P /\
  KR P + (lin3d25_window.UoN P + lin3s6_kd.KdC P) + 4104 <= OGc (S P) (KR P) true /\
  0 <= KR P + (lin3d25_window.UoN P + lin3s6_kd.KdC P) /\ 0 <= lin3d25_window.UoN P + lin3s6_kd.KdC P /\
  (4096 <= 6 * lin3e0_fastphi.LpF P)%N.
Section LvI.
Variables (P h : nat) (c lam kap lo M : Z) (ent : bool) (k0 : nat) (D0 : Z).
Hypothesis HKc : LvK P h c lam kap lo M ent k0 D0.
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
Let HW : Wok2 P h c = true. Proof. exact (proj1 (proj2 (proj2 HKc))). Qed.
Let Hlo0 : 0 <= lo. Proof. exact (proj1 (proj2 (proj2 (proj2 HKc)))). Qed.
Let Hrng : forall r, lo <= r <= M -> RangeZ2 P r. Proof. exact (proj1 (proj2 (proj2 (proj2 (proj2 HKc))))). Qed.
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
Definition B0of : Z := KR P + (lin3d25_window.UoN P + lin3s6_kd.KdC P) + 4 + Z.max 4100 (MRof P M + 4).
Let B0 := B0of.
Definition lvOf (s : lst) : lev := let '(rs, Gx, oa, ob) := s in (gapsOf P rs ++ [Gx], oa, ob).
Definition GI (s : lst) : Prop :=
  let '(rs, Gx, oa, ob) := s in
  match oa, ob with
  | None, None => B0 <= Z.of_N Gx
  | None, Some _ => K + UKv + 4104 <= Z.of_N Gx
  | Some g, None => Gx = L6 /\ (4100 <= g)%N /\ MR + 4 <= Z.of_N g
  | Some g, Some _ => Gx = L6 /\ (4100 <= g)%N
  end.
Definition InvL (s : lst) : Prop := TrGL h c lam kap lo M (fst (fst (fst s))) /\ GI s.
Definition First (r : Z) (rs : list Z) : Prop :=
  r mod mZ h = c /\ lo <= r /\ match rs with [] => 0 <= vL lam kap r | r0 :: _ => r = lam * r0 + kap end.
Definition capS (r : Z) (rs : list Z) : Prop :=
  muL lam ^ Z.of_nat (length rs) * vL lam kap r <= lam ^ Z.of_nat (length rs) * vL lam kap M.
Definition newL (r : Z) (rs : list Z) : list Z := trR K r (map (gOut K) rs).
Lemma Cr2_step rz G2 Gs : rz mod mZ h = c -> lo <= rz <= M -> (4096 <= G2)%N ->
  CrossZ2 P (gz G2 + 4 * rz - KR P) Gs -> CrossZ2 P rz (G2 :: Gs).
Proof.
  intros Hr Hb HG HC. cbn [CrossZ2]. assert (H0 : 0 <= rz) by (clear - Hb Hlo0; lia).
  split; [exact H0|]. split; [|split; assumption].
  apply (Wok2_land P h c); [exact HW|rewrite Z2N.id by exact H0; exact Hr|rewrite Z2N.id by exact H0; exact (Hrng rz Hb)].
Qed.
Lemma A_nonneg : 0 <= A.
Proof. unfold A. assert (0 <= 4 ^ Z.of_nat P) by (apply Z.pow_nonneg; lia). lia. Qed.
Lemma cross_core rs r Gx : TrGL h c lam kap lo M rs -> First r rs -> capS r rs -> (4096 <= Gx)%N ->
  let l := newL r rs in
  CrossZ2 P r (gapsOf P rs ++ [Gx]) /\ TrGL h c lam kap lo M l /\ length l = S (length rs) /\
  trR K r (map gz (gapsOf P rs)) = l /\
  rAt K r (map gz (gapsOf P rs)) = last l 0 /\ last l 0 mod mZ h = c /\ lo <= last l 0 <= M /\
  removelast (trR K r (map gz (gapsOf P rs ++ [Gx]))) = l /\
  rAt K r (map gz (gapsOf P rs ++ [Gx])) = gz Gx + 4 * last l 0 - K /\
  (exists tl, l = r :: tl).
Proof.
  intros HT (Hr & Hlo & Haff) Hcap HGx l.
  pose proof (e27_trail_next1 P h c lam kap lo M Hlam (CrossZ2 P) (fun _ => I) Cr2_step Hgap rs r Gx HT Hr Haff Hlo Hcap HGx)
    as (C1 & C2 & C3 & _).
  assert (EG : map gz (gapsOf P rs) = map (gOut K) rs).
  { apply (gzL_gapsOf P h c lam kap lo M Hgap). destruct HT as (_ & H2 & _). exact H2. }
  fold K in C2, C3. rewrite EG in C2, C3. fold (newL r rs) in C2, C3. fold l in C2, C3.
  assert (Hne : l <> []) by (intro E; rewrite E in C3; discriminate).
  destruct C2 as (T1 & T2 & T3 & T4).
  assert (EL : rAt K r (map gz (gapsOf P rs)) = last l 0) by (rewrite EG; unfold l, newL; symmetry; apply trR_last).
  split; [exact C1|]. split; [exact (conj T1 (conj T2 (conj T3 T4)))|]. split; [exact C3|].
  split; [rewrite EG; reflexivity|]. split; [exact EL|].
  split; [exact (Forall_last_ne _ 0 l T1 Hne)|]. split; [exact (Forall_last_ne _ 0 l T2 Hne)|].
  split; [rewrite map_app; cbn [map]; rewrite lin3e11_inv.trR_snoc, EG; reflexivity|].
  split; [rewrite map_app; cbn [map]; rewrite lin3e32_lv2.rAt_snoc, EL; reflexivity|].
  unfold l, newL. apply trR_hd.
Qed.
Lemma hd_removelast (r : Z) tl : match removelast (r :: tl) with [] => True | x :: _ => x = r end.
Proof. destruct tl; [exact I|reflexivity]. Qed.
Theorem lv_place X r rs Gx ob z : InvL (rs, Gx, None, ob) -> First r rs -> capS r rs ->
  let l := newL r rs in
  let g' := Z.to_N (gz Gx + 4 * last l 0 - K - UKv) in
  AscV P X r (lvOf (rs, Gx, None, ob) :: z) (Z.to_N X) (lvOf (l, L6, Some g', ob) :: z) /\
  InvL (l, L6, Some g', ob) /\ (exists tl, l = r :: tl).
Proof.
  intros [HT HG] HF HC l g'. cbn [fst] in HT.
  assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  assert (HGx : K + UKv + 4104 <= Z.of_N Gx).
  { cbn [GI] in HG. destruct ob; [exact HG|]. revert HG. unfold B0, B0of. fold K UKv MR. generalize (MR + 4), K, UKv. clear. intros. lia. }
  assert (HGx4 : (4096 <= Gx)%N) by (clear - HGx HKU; lia).
  destruct (cross_core rs r Gx HT HF HC HGx4) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10). fold l in C2, C3, C4, C5, C6, C7, C8, C9, C10.
  assert (Hl0 : 0 <= last l 0) by (clear - C7 Hlo0; lia).
  pose proof (ascV_place2 P X r (gapsOf P rs ++ [Gx]) ob z HP1 C1) as HA. cbv zeta in HA.
  fold K in HA. rewrite C8, C9 in HA. rewrite <- (KR_KU P HP1) in HA. fold K UKv in HA.
  assert (Hre : 0 <= gz Gx + 4 * last l 0 - K - UKv) by (unfold gz; clear - HGx Hl0; lia).
  split; [|split; [|exact C10]].
  - exact (HA ltac:(clear - Hre HUK; lia) Hre).
  - split; [exact C2|]. cbn [GI]. unfold g'.
    destruct ob as [gf|]; (split; [reflexivity|]).
    + rewrite <- (Z2N.id _ Hre) in Hre. unfold gz in *. clear - HGx Hl0. lia.
    + cbn [GI] in HG. unfold B0, B0of in HG. fold K UKv MR in HG. unfold gz. revert HG. generalize (MR + 4). clear - Hl0. intros. lia.
Qed.
Theorem lv_merge X r rs g z : InvL (rs, L6, Some g, None) -> First r rs -> capS r rs ->
  let l := newL r rs in
  let rl := last l 0 in
  let own := Z.to_N ((A + 1) * rl + OG) in
  let gB := Z.to_N (Z.of_N g - 4 - (A * rl + PEv - psi (FE PE tE) 0) - Z.of_nat (cOv PE)) in
  AscV P X r (lvOf (rs, L6, Some g, None) :: z) (Z.to_N X) (lvOf (removelast l, own, None, Some gB) :: z) /\
  InvL (removelast l, own, None, Some gB) /\ match removelast l with [] => True | x :: _ => x = r end.
Proof.
  intros [HT HG] HF HC l rl own gB. cbn [fst] in HT. cbn [GI] in HG. destruct HG as (_ & Hg & Hroom).
  destruct (cross_core rs r L6 HT HF HC HL6) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _ & _ & tl & C10). fold l in C2, C3, C4, C5, C6, C7, C10.
  fold rl in C5, C6, C7.
  assert (Hl0 : 0 <= rl) by (clear - C7 Hlo0; lia).
  pose proof A_nonneg as HA0.
  assert (HArl : A * rl <= A * M) by (apply Z.mul_le_mono_nonneg_l; [exact HA0|exact (proj2 C7)]).
  assert (HArl0 : 0 <= A * rl) by (apply Z.mul_nonneg_nonneg; assumption).
  pose proof (ascV_merge2 P HP ent k0 h c K D0 eq_refl HD Hwin Hhbc X r (gapsOf P rs) g z C1) as HA. cbv zeta in HA.
  rewrite C4, C5 in HA. fold A q PE OG PEv in HA. fold rl in HA.
  assert (B1 : 0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P) by (clear - HD0 Hl0 HMb C7; lia).
  assert (B2 : 0 <= (A + 1) * rl + OG) by (clear - HArl0 Hl0 HOG HKU; lia).
  assert (B3 : A * rl + PEv - psi (FE PE tE) 0 + Z.of_nat (cOv PE) <= Z.of_N g - 4).
  { revert Hroom HArl. unfold MR, MRof. fold A q K PE PEv. generalize (A * rl), (A * M), (psi (FE PE tE) 0), (cOv PE), PEv. clear. intros. lia. }
  split; [exact (HA B1 C6 Hg B2 B3)|]. split.
  - split; [cbn [fst]; rewrite removelast_firstn_len; apply TrGL_firstn; exact C2|].
    cbn [GI]. unfold own. rewrite (Z2N.id _ B2). clear - HArl0 Hl0 HOG. lia.
  - rewrite C10. apply hd_removelast.
Qed.
Theorem lv_carry X r rs g gf z (kc0 jc kk : nat) Y1 z' : InvL (rs, L6, Some g, Some gf) -> First r rs -> capS r rs ->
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
  cbn [fst] in HT. cbn [GI] in HG. destruct HG as (_ & Hg).
  destruct (cross_core rs r L6 HT HF HC HL6) as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & _ & _ & tl & C10). fold l in C2, C3, C4, C5, C6, C7, C10.
  fold rl in C5, C6, C7.
  assert (Hl0 : 0 <= rl) by (clear - C7 Hlo0; lia).
  assert (B1 : 0 <= D0 + 4 * rl <= 4 ^ Z.of_nat P) by (clear - HD0 Hl0 HMb C7; lia).
  assert (HY1 : (2 <= Y1)%N).
  { revert HB. unfold B0, B0of. fold K UKv MR. generalize (MR + 4). clear - HKU. intros. lia. }
  pose proof (ascV_carry2 P HP ent k0 h c K D0 eq_refl HD Hwin Hhbc X r (gapsOf P rs) g gf z kc0 jc kk Y1 z' C1) as HA.
  cbv zeta in HA. rewrite C4, C5 in HA. fold A q PE Pc P' OG PEv in HA. fold rl in HA. fold psiEd in HA. fold Yz y Psi15 in HA.
  split; [exact (HA B1 C6 Hg Hdebc HY0 HY5 HWc Hy HU X2 b2 EX2 Eb2 HAV HY1)|]. split.
  - split; [cbn [fst]; rewrite removelast_firstn_len; apply TrGL_firstn; exact C2|]. exact HB.
  - rewrite C10. apply hd_removelast.
Qed.
Theorem lv_top X r : 0 <= r -> Z.max 4100 (MR + 4) <= r - UKv ->
  let g' := Z.to_N (r - UKv) in
  AscV P X r [] (Z.to_N X) [lvOf ([], L6, Some g', None)] /\ InvL ([], L6, Some g', None).
Proof.
  intros Hr Hg g'. assert (HP1 : (1 <= P)%nat) by (clear - HP; lia).
  split.
  - exact (ascV_nil P X r HP1 ltac:(fold UKv; clear - Hg; lia) Hr).
  - split; [apply TrGL_nil|]. cbn [GI]. split; [reflexivity|]. unfold g'. revert Hg. generalize (MR + 4). clear. intros. lia.
Qed.
End LvI.
