From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e18_geo lin3e18_inv lin3e27_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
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
