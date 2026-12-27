(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi e16_to_e16_chk e17_to_f74_low e27_to_e28_merge
 e27_to_xv8_fall m1_to_m2_reent.
From L3 Require lin3e27_geo.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e27_cert.
Import lin3e27_geo.
Lemma res_affL m c lam kap r : 0 < m -> r mod m = c -> (kap + (lam - 1) * c) mod m = 0 -> (lam * r + kap) mod m = c.
Proof.
  intros Hm Hr Hc. pose proof (Z.div_mod r m ltac:(lia)) as D. rewrite Hr in D.
  pose proof (Z.div_mod (kap + (lam - 1) * c) m ltac:(lia)) as D2. rewrite Hc in D2.
  set (t := r / m) in *. set (u := (kap + (lam - 1) * c) / m) in *.
  assert (Ek : kap = m * u - (lam - 1) * c) by lia.
  replace (lam * r + kap) with (c + (lam * t + u) * m) by (rewrite D, Ek; ring).
  rewrite Z.mod_add by lia. rewrite <- Hr. apply Z.mod_mod. lia.
Qed.
Lemma capL_anti lam C V V' j j' : 2 <= lam -> 0 <= V' <= V -> (j' <= j)%nat -> capL lam C V j -> capL lam C V' j'.
Proof.
  intros Hl [H0 HV] Hj H.
  assert (H1 : capL lam C V j').
  { revert H. induction Hj as [|j0 Hj IH]; intro H; [exact H|]. apply IH. apply (capL_mono lam Hl C V j0); [lia|exact H]. }
  unfold capL in *. eapply Z.le_trans; [|exact H1].
  apply Z.mul_le_mono_nonneg_l; [apply Z.pow_nonneg; unfold muL; lia|exact HV].
Qed.
End lin3e27_cert.

Module lin3e27_inv.
Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e18_geo lin3e18_inv lin3e27_geo.
Definition TrGL (h : nat) (c lam kap lo M : Z) (rs : list Z) : Prop :=
  Forall (fun r => r mod mZ h = c) rs /\ Forall (fun r => lo <= r <= M) rs /\ GeoL lam kap rs /\
  Forall (fun r => 0 <= vL lam kap r) rs.
Lemma TrGL_nil h c lam kap lo M : TrGL h c lam kap lo M [].
Proof. repeat split; constructor. Qed.
Theorem TrGL_firstn h c lam kap lo M rs k : TrGL h c lam kap lo M rs -> TrGL h c lam kap lo M (firstn k rs).
Proof.
  intros (H1 & H2 & H3 & H4). repeat split; [apply Forall_firstn; exact H1|apply Forall_firstn; exact H2|
    apply GeoL_firstn; exact H3|apply Forall_firstn; exact H4].
Qed.
Section Gen.
Variables (P h : nat) (c lam kap lo M : Z).
Hypothesis Hlam : 2 <= lam.
Variable Cr : Z -> list N -> Prop.
Hypothesis Cr_nil : forall rz, Cr rz [].
Hypothesis Cr_step : forall rz G2 Gs, rz mod mZ h = c -> lo <= rz <= M -> (4096 <= G2)%N ->
  Cr (gz G2 + 4 * rz - KR P) Gs -> Cr rz (G2 :: Gs).
Hypothesis Hgap : forall r, lo <= r <= M -> 4100 <= KR P + 4 - 3 * r.
Let T := TrGL h c lam kap lo M.
Lemma gzL_gapsOf rs : Forall (fun r => lo <= r <= M) rs -> map gz (gapsOf P rs) = map (gOut (KR P)) rs.
Proof.
  intro H. unfold gapsOf. rewrite map_map. induction H as [|r rs Hr _ IH]; [reflexivity|].
  cbn [map]. rewrite IH. f_equal. pose proof (Hgap r Hr). unfold gz, gOut. rewrite Z2N.id by lia. lia.
Qed.
Lemma GapOKL_gapsOf rs : Forall (fun r => lo <= r <= M) rs ->
  Forall (fun r => r mod mZ h = c) rs -> Forall (GapOK P h c) (gapsOf P rs).
Proof.
  intro H. unfold gapsOf. induction H as [|r rs Hr _ IH]; intro Hc; [constructor|].
  cbn [map]. constructor; [|apply IH; exact (Forall_inv_tail Hc)].
  pose proof (Hgap r Hr) as Hb. split; [lia|]. rewrite Z2N.id by lia.
  replace (KR P + 4 - 3 * r) with (KR P + 6 - 3 * r - 2) by lia. apply block_res. exact (Forall_inv Hc).
Qed.
Theorem Cr_all : forall Gs rz, rz mod mZ h = c -> Forall (GapOK P h c) Gs ->
  Forall (fun r => lo <= r <= M) (removelast (trR (KR P) rz (map gz Gs))) -> Cr rz Gs.
Proof.
  induction Gs as [|G2 Gs IH]; intros rz Hr HG HR; [apply Cr_nil|].
  pose proof (Forall_inv HG) as [Hg1 Hg2]. pose proof (Forall_inv_tail HG) as HG'.
  cbn [map trR] in HR.
  assert (ERL : forall (x : Z) l, l <> [] -> removelast (x :: l) = x :: removelast l)
    by (intros x l Hl; destruct l; [contradiction|reflexivity]).
  rewrite ERL in HR by apply trR_ne.
  apply Cr_step; [exact Hr|exact (Forall_inv HR)|exact Hg1|].
  apply IH; [exact (res_step P h c rz G2 Hr Hg2)|exact HG'|exact (Forall_inv_tail HR)].
Qed.
Lemma Cr_app A : forall rz B, rz mod mZ h = c -> Forall (GapOK P h c) A ->
  Forall (fun r => lo <= r <= M) (removelast (trR (KR P) rz (map gz A))) ->
  Cr (rAt (KR P) rz (map gz A)) B -> Cr rz (A ++ B).
Proof.
  induction A as [|G2 A IH]; intros rz B Hr HG HR HB; [exact HB|].
  pose proof (Forall_inv HG) as [Hg1 Hg2]. pose proof (Forall_inv_tail HG) as HG'.
  cbn [map trR] in HR.
  assert (ERL : forall (x : Z) l, l <> [] -> removelast (x :: l) = x :: removelast l)
    by (intros x l Hl; destruct l; [contradiction|reflexivity]).
  rewrite ERL in HR by apply trR_ne. cbn [app].
  apply Cr_step; [exact Hr|exact (Forall_inv HR)|exact Hg1|].
  apply IH; [exact (res_step P h c rz G2 Hr Hg2)|exact HG'|exact (Forall_inv_tail HR)|exact HB].
Qed.
Lemma nextL_range rs r' : T rs ->
  match rs with [] => 0 <= vL lam kap r' | r :: _ => r' = lam * r + kap end -> lo <= r' ->
  let l := trR (KR P) r' (map (gOut (KR P)) rs) in
  GeoL lam kap l /\ Forall2 (fun a b => vL lam kap b = lam * vL lam kap a) rs (removelast l) /\ 0 <= vL lam kap r' /\
  match rev rs with [] => True | rl :: _ => vL lam kap (rAt (KR P) r' (map (gOut (KR P)) rs)) = muL lam * vL lam kap rl end /\
  (forall k, (k <= length rs)%nat ->
     muL lam ^ Z.of_nat (pred k) * vL lam kap r' <= lam ^ Z.of_nat (pred k) * vL lam kap M ->
     Forall (fun r => lo <= r <= M) (firstn k l) /\ Forall (fun r => 0 <= vL lam kap r) (firstn k l)).
Proof.
  intros (Hres & Hrng & Hgeo & Hnn) Hr Hlo l.
  assert (Hr2 : match rs with [] => True | r :: _ => vL lam kap r' = lam * vL lam kap r end).
  { destruct rs as [|r rs0]; [exact I|]. apply (vL_aff lam Hlam). exact Hr. }
  assert (Hv : 0 <= vL lam kap r').
  { destruct rs as [|r rs0]; [exact Hr|]. pose proof (Forall_inv Hnn) as H0. cbv beta in H0. rewrite Hr2.
    apply Z.mul_nonneg_nonneg; lia. }
  destruct (geoL_next lam kap (KR P) rs r' Hgeo Hr2) as (G1 & G2 & G3). fold l in G1, G2.
  split; [exact G1|]. split; [exact G2|]. split; [exact Hv|]. split; [exact G3|].
  intros k Hk Hcap.
  destruct k as [|k]; [split; constructor|].
  destruct (trR_hd (KR P) (map (gOut (KR P)) rs) r') as [tl Etl]. fold l in Etl.
  assert (Hlen : length l = S (length rs)) by (unfold l; rewrite trR_length, length_map; reflexivity).
  pose proof (GeoL_firstn lam kap l (S k) G1) as G4. rewrite Etl in G4 |- *. cbn [firstn] in G4 |- *.
  assert (Hl2 : length (firstn k tl) = k).
  { apply firstn_length_le. rewrite Etl in Hlen. cbn [length] in Hlen. lia. }
  cbn [pred] in Hcap. rewrite <- Hl2 in Hcap.
  pose proof (geoL_range lam Hlam kap r' (firstn k tl) lo M G4 Hv Hlo Hcap) as R.
  split; eapply Forall_impl; try exact R; intros x Hx; cbv beta in Hx; tauto.
Qed.
Theorem e27_trail_next rs r' : T rs -> r' mod mZ h = c ->
  match rs with [] => 0 <= vL lam kap r' | r :: _ => r' = lam * r + kap end -> lo <= r' ->
  muL lam ^ Z.of_nat (pred (length rs)) * vL lam kap r' <= lam ^ Z.of_nat (pred (length rs)) * vL lam kap M ->
  let Gs := gapsOf P rs in
  let rs' := removelast (trR (KR P) r' (map gz Gs)) in
  Cr r' Gs /\ T rs' /\ length rs' = length rs /\
  Forall2 (fun a b => vL lam kap b = lam * vL lam kap a) rs rs' /\
  rAt (KR P) r' (map gz Gs) mod mZ h = c /\
  match rev rs with [] => True | rl :: _ => vL lam kap (rAt (KR P) r' (map gz Gs)) = muL lam * vL lam kap rl end.
Proof.
  intros HI Hr' Haff Hlo Hcap Gs rs'.
  pose proof HI as (Hres & Hrng & Hgeo & Hnn).
  assert (EG : map gz Gs = map (gOut (KR P)) rs) by (apply gzL_gapsOf; assumption).
  assert (HG : Forall (GapOK P h c) Gs) by (apply GapOKL_gapsOf; assumption).
  destruct (nextL_range rs r' HI Haff Hlo) as (G1 & G2 & Hv & G3 & G4). cbv zeta in *.
  rewrite <- EG in G1, G2, G3, G4. fold rs' in G2.
  assert (Hlen : length (trR (KR P) r' (map gz Gs)) = S (length rs)).
  { rewrite trR_length, EG, length_map. reflexivity. }
  assert (Hlen' : length rs' = length rs) by (unfold rs'; rewrite removelast_length, Hlen; reflexivity).
  assert (Efn : rs' = firstn (length rs) (trR (KR P) r' (map gz Gs))).
  { unfold rs'. rewrite removelast_firstn_len, Hlen. reflexivity. }
  destruct (G4 (length rs) (le_n _) Hcap) as [Hrng' Hnn']. rewrite <- Efn in Hrng', Hnn'.
  assert (Hall : Forall (fun r => r mod mZ h = c) (trR (KR P) r' (map gz Gs))) by (apply res_keep; assumption).
  split; [|split; [|split; [exact Hlen'|split; [exact G2|split; [|exact G3]]]]].
  - apply Cr_all; assumption.
  - split; [exact (Forall_removelast _ _ Hall)|]. split; [exact Hrng'|]. split; [|exact Hnn'].
    apply GeoL_removelast. exact G1.
  - rewrite <- trR_last. pose proof (lin3e9_inv.trR_ne (KR P) r' (map gz Gs)) as Hne.
    revert Hall Hne. generalize (trR (KR P) r' (map gz Gs)). intros l Hall Hne.
    induction l as [|x l IH]; [contradiction|]. destruct l as [|y l]; [exact (Forall_inv Hall)|].
    change (last (x :: y :: l) 0) with (last (y :: l) 0). apply IH; [exact (Forall_inv_tail Hall)|discriminate].
Qed.
Theorem e27_trail_next1 rs r' Gx : T rs -> r' mod mZ h = c ->
  match rs with [] => 0 <= vL lam kap r' | r :: _ => r' = lam * r + kap end -> lo <= r' ->
  muL lam ^ Z.of_nat (length rs) * vL lam kap r' <= lam ^ Z.of_nat (length rs) * vL lam kap M ->
  (4096 <= Gx)%N ->
  let l := trR (KR P) r' (map gz (gapsOf P rs)) in
  Cr r' (gapsOf P rs ++ [Gx]) /\ T l /\ length l = S (length rs) /\
  Forall2 (fun a b => vL lam kap b = lam * vL lam kap a) rs (removelast l).
Proof.
  intros HI Hr' Haff Hlo Hcap HGx l.
  pose proof HI as (Hres & Hrng & Hgeo & Hnn).
  assert (EG : map gz (gapsOf P rs) = map (gOut (KR P)) rs) by (apply gzL_gapsOf; assumption).
  assert (HG : Forall (GapOK P h c) (gapsOf P rs)) by (apply GapOKL_gapsOf; assumption).
  destruct (nextL_range rs r' HI Haff Hlo) as (G1 & G2 & Hv & G3 & G4). cbv zeta in *.
  rewrite <- EG in G1, G2, G3. fold l in G1, G2.
  assert (Hll : length l = S (length rs)) by (unfold l; rewrite trR_length, EG, length_map; reflexivity).
  destruct (trR_hd (KR P) (map gz (gapsOf P rs)) r') as [tl Etl]. fold l in Etl.
  assert (Htl : length tl = length rs) by (rewrite Etl in Hll; cbn [length] in Hll; lia).
  rewrite Etl in G1. rewrite <- Htl in Hcap.
  pose proof (geoL_range lam Hlam kap r' tl lo M G1 Hv Hlo Hcap) as R. rewrite <- Etl in R, G1.
  assert (Hrng' : Forall (fun r => lo <= r <= M) l) by (eapply Forall_impl; [|exact R]; intros x Hx; cbv beta in Hx; tauto).
  assert (Hnn' : Forall (fun r => 0 <= vL lam kap r) l) by (eapply Forall_impl; [|exact R]; intros x Hx; cbv beta in Hx; tauto).
  assert (Hall : Forall (fun r => r mod mZ h = c) l) by (apply res_keep; assumption).
  assert (El : l = removelast l ++ [rAt (KR P) r' (map gz (gapsOf P rs))]).
  { unfold l at 1. rewrite <- (trR_last (KR P) (map gz (gapsOf P rs)) r'). fold l.
    apply app_removelast_last. unfold l. apply lin3e9_inv.trR_ne. }
  assert (Hlast : rAt (KR P) r' (map gz (gapsOf P rs)) mod mZ h = c /\ lo <= rAt (KR P) r' (map gz (gapsOf P rs)) <= M).
  { rewrite El in Hall, Hrng'. apply Forall_app in Hall, Hrng'. destruct Hall as [_ A], Hrng' as [_ B].
    split; [exact (Forall_inv A)|exact (Forall_inv B)]. }
  destruct Hlast as [Hlr Hlrng].
  split; [|split; [|split; [exact Hll|exact G2]]].
  - apply Cr_app; [exact Hr'|exact HG|fold l; apply Forall_removelast; exact Hrng'|].
    apply Cr_step; [exact Hlr|exact Hlrng|exact HGx|apply Cr_nil].
  - split; [exact Hall|]. split; [exact Hrng'|]. split; [exact G1|exact Hnn'].
Qed.
End Gen.
End lin3e27_inv.

Module lin3e34_tr.
Import lin3t_round lin3b1_jump lin3m2_ahalf lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e12_inv2 lin3e11_inv lin3e16_child lin3e18_geo
 lin3e19_cert lin3e20_zone lin3e27_geo lin3e27_merge lin3e27_law lin3e27_cert lin3e28_merge lin3e28_cert lin3e30_carry lin3e30_lv2 lin3e32_lv2
 lin3e27_inv.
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
Variables (P h:nat) (c lam kap lo M:Z).
Let L6 := (6 * lin3e0_fastphi.LpF P)%N.
Let K := KR P.
Let UKv := lin3d25_window.UoN P + lin3s6_kd.KdC P.
Let MR := MRof P M.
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
Lemma hd_removelast (r : Z) tl : match removelast (r :: tl) with [] => True | x :: _ => x = r end.
Proof. destruct tl; [exact I|reflexivity]. Qed.
End LvI.
End lin3e34_tr.

Module lin3e38_up.
Import lin3t_round lin3b1_jump lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e16_child lin3e19_cert lin3e20_zone lin3e27_geo lin3e27_merge
 lin3e27_law lin3e28_cert lin3e30_carry lin3e34_tr.
Definition rsOf (s : lst) : list Z := fst (fst (fst s)).
Section UpL.
Variables (P h:nat) (c lam kap lo M:Z).
Variables (K UKv A OG PEt psiE0 cOvv MR B0 PE8 m5 CDv FFc Pcz psiO0 uEcQ ccU : Z) (L6 : N) (PEn : nat).
Hypothesis EK : K = KR P.
Variable up : Z -> Z -> list lev -> option (N * list lev).
Variables kc0 jc kk : nat.
Definition capSb (r : Z) (rs : list Z) : bool :=
  muL lam ^ Z.of_nat (length rs) * vL lam kap r <=? lam ^ Z.of_nat (length rs) * vL lam kap M.
Lemma capSb_ok r rs : capSb r rs = true -> capS lam kap M r rs.
Proof. unfold capSb, capS. apply Z.leb_le. Qed.
Definition newLv (r : Z) (rs : list Z) : list Z := trR K r (map (gOut K) rs).
Lemma newLv_eq r rs : newLv r rs = newL P r rs.
Proof. unfold newLv, newL. rewrite EK. reflexivity. Qed.
Definition upL (X r : Z) (lv : option lst) (z3 : list lev) : option (N * lst * list lev) :=
  match lv with
  | None =>
    match z3 with
    | [] => if ((0 <=? r) && (Z.max 4100 (MR + 4) <=? r - UKv))%bool
            then Some (Z.to_N X, ([], L6, Some (Z.to_N (r - UKv)), None), []) else None
    | _ => None
    end
  | Some (rs, Gx, None, ob) =>
    let l := newLv r rs in
    if capSb r rs then Some (Z.to_N X, (l, L6, Some (Z.to_N (gz Gx + 4 * last l 0 - K - UKv)), ob), z3) else None
  | Some (rs, Gx, Some g, None) =>
    let l := newLv r rs in
    let rl := last l 0 in
    if capSb r rs
    then Some (Z.to_N X, (removelast l, Z.to_N ((A + 1) * rl + OG), None,
                          Some (Z.to_N (Z.of_N g - 4 - (A * rl + PEt - psiE0) - cOvv))), z3)
    else None
  | Some (rs, Gx, Some g, Some gf) =>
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
    then match up (6 + EX / 15) (y - EB / 15) z3 with
         | Some (Y3, z3') =>
           if B0 <=? Z.of_N (Y3 - 2) then Some (Z.to_N X, (removelast l, (Y3 - 2)%N, None, None), z3') else None
         | None => None
         end
    else None
  end.
Definition zoneOf (lv : option lst) (z3 : list lev) : list lev := match lv with None => z3 | Some s => lvOf P s :: z3 end.
Definition PreZ (r : Z) (lv : option lst) : Prop :=
  match lv with None => True | Some s => InvL P h c lam kap lo M s /\ First h c lam kap lo r (rsOf s) end.
End UpL.
End lin3e38_up.
