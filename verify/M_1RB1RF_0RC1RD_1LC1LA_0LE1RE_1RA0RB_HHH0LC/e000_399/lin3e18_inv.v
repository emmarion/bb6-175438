From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e18_geo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition TrG (P h : nat) (c cr : Z) (rs : list Z) : Prop :=
  Forall (fun r => r mod mZ h = c) rs /\ Forall (RangeZ P) rs /\ Geo cr rs /\ Forall (fun r => 0 <= vv cr r) rs.
Lemma Forall_firstn {A} (Q : A -> Prop) l : forall k, Forall Q l -> Forall Q (firstn k l).
Proof.
  induction l as [|x l IH]; intros k H; [destruct k; constructor|]. destruct k as [|k]; [constructor|].
  cbn [firstn]. constructor; [exact (Forall_inv H)|apply IH; exact (Forall_inv_tail H)].
Qed.
Theorem TrG_firstn P h c cr rs k : TrG P h c cr rs -> TrG P h c cr (firstn k rs).
Proof.
  intros (H1 & H2 & H3 & H4). repeat split; [apply Forall_firstn; exact H1|apply Forall_firstn; exact H2|
    apply Geo_firstn; exact H3|apply Forall_firstn; exact H4].
Qed.
Section Next.
Variables (P h : nat) (c cr : Z).
Hypothesis HP : (1 <= P)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Lemma next_range rs r' : TrG P h c cr rs ->
  match rs with [] => 0 <= vv cr r' | r :: _ => r' = 256 * r + cr end ->
  Z.of_N (RloN P) <= r' ->
  let l := trR (KR P) r' (map (gOut (KR P)) rs) in
  Geo cr l /\ Forall2 (fun a b => vv cr b = 256 * vv cr a) rs (removelast l) /\ 0 <= vv cr r' /\
  match rev rs with [] => True | rl :: _ => vv cr (rAt (KR P) r' (map (gOut (KR P)) rs)) = 1021 * vv cr rl end /\
  (forall k, (k <= length rs)%nat ->
     1021 ^ Z.of_nat (pred k) * vv cr r' <= 256 ^ Z.of_nat (pred k) * (255 * (AP P + 1) + cr) ->
     Forall (RangeZ P) (firstn k l) /\ Forall (fun r => 0 <= vv cr r) (firstn k l)).
Proof.
  intros (Hres & Hrng & Hgeo & Hnn) Hr Hlo l.
  assert (Hv : 0 <= vv cr r').
  { destruct rs as [|r rs0]; [exact Hr|]. pose proof (Forall_inv Hnn) as H0. cbv beta in H0. unfold vv in *. lia. }
  assert (Hr2 : match rs with [] => True | r :: _ => vv cr r' = 256 * vv cr r end).
  { destruct rs as [|r rs0]; [exact I|]. unfold vv. lia. }
  destruct (geo_next (KR P) cr rs r' Hgeo Hr2) as (G1 & G2 & G3). fold l in G1, G2.
  split; [exact G1|]. split; [exact G2|]. split; [exact Hv|]. split; [exact G3|].
  intros k Hk Hcap.
  destruct k as [|k]; [split; constructor|].
  destruct (trR_hd (KR P) (map (gOut (KR P)) rs) r') as [tl Etl]. fold l in Etl.
  assert (Hlen : length l = S (length rs)) by (unfold l; rewrite trR_length, length_map; reflexivity).
  pose proof (Geo_firstn cr l (S k) G1) as G4. rewrite Etl in G4 |- *. cbn [firstn] in G4 |- *.
  assert (Hl2 : length (firstn k tl) = k).
  { apply firstn_length_le. rewrite Etl in Hlen. cbn [length] in Hlen. lia. }
  cbn [pred] in Hcap. rewrite <- Hl2 in Hcap.
  pose proof (geo_range cr r' (firstn k tl) (Z.of_N (RloN P)) (AP P + 1) G4 Hv Hlo Hcap) as R.
  split; eapply Forall_impl; try exact R; intros x Hx; cbv beta in Hx.
  - apply RangeZ_of; [exact HP|lia|lia].
  - lia.
Qed.
Theorem e18_trail_next rs r' : TrG P h c cr rs -> r' mod mZ h = c ->
  match rs with [] => 0 <= vv cr r' | r :: _ => r' = 256 * r + cr end ->
  Z.of_N (RloN P) <= r' ->
  1021 ^ Z.of_nat (pred (length rs)) * vv cr r' <= 256 ^ Z.of_nat (pred (length rs)) * (255 * (AP P + 1) + cr) ->
  let Gs := gapsOf P rs in
  let rs' := removelast (trR (KR P) r' (map gz Gs)) in
  CrossZ P r' Gs /\ TrG P h c cr rs' /\ length rs' = length rs /\
  Forall2 (fun a b => vv cr b = 256 * vv cr a) rs rs' /\
  rAt (KR P) r' (map gz Gs) mod mZ h = c /\
  match rev rs with [] => True | rl :: _ => vv cr (rAt (KR P) r' (map gz Gs)) = 1021 * vv cr rl end.
Proof.
  intros HI Hr' Haff Hlo Hcap Gs rs'.
  pose proof HI as (Hres & Hrng & Hgeo & Hnn).
  assert (EG : map gz Gs = map (gOut (KR P)) rs) by (apply gz_gapsOf; assumption).
  assert (HG : Forall (GapOK P h c) Gs) by (apply GapOK_gapsOf; assumption).
  destruct (next_range rs r' HI Haff Hlo) as (G1 & G2 & Hv & G3 & G4). cbv zeta in *.
  rewrite <- EG in G1, G2, G3, G4. fold rs' in G2.
  assert (Hlen : length (trR (KR P) r' (map gz Gs)) = S (length rs)).
  { rewrite trR_length, EG, length_map. reflexivity. }
  assert (Hlen' : length rs' = length rs) by (unfold rs'; rewrite removelast_length, Hlen; reflexivity).
  assert (Efn : rs' = firstn (length rs) (trR (KR P) r' (map gz Gs))).
  { unfold rs'. rewrite removelast_firstn_len, Hlen. reflexivity. }
  destruct (G4 (length rs) (le_n _) Hcap) as [Hrng' Hnn']. rewrite <- Efn in Hrng', Hnn'.
  assert (Hall : Forall (fun r => r mod mZ h = c) (trR (KR P) r' (map gz Gs))) by (apply res_keep; assumption).
  split; [|split; [|split; [exact Hlen'|split; [exact G2|split; [|exact G3]]]]].
  - apply (inv_cross P h c HW Gs r' Hr' HG). apply RangeAll_trR. exact Hrng'.
  - split; [exact (Forall_removelast _ _ Hall)|]. split; [exact Hrng'|]. split; [|exact Hnn'].
    apply Geo_removelast. exact G1.
  - rewrite <- trR_last. pose proof (lin3e9_inv.trR_ne (KR P) r' (map gz Gs)) as Hne.
    revert Hall Hne. generalize (trR (KR P) r' (map gz Gs)). intros l Hall Hne.
    induction l as [|x l IH]; [contradiction|]. destruct l as [|y l]; [exact (Forall_inv Hall)|].
    change (last (x :: y :: l) 0) with (last (y :: l) 0). apply IH; [exact (Forall_inv_tail Hall)|discriminate].
Qed.
Theorem e18_c2c rs s n G l0 rr : (s <= 2 * LpN (S P))%N ->
  let r' := Z.of_N G - Z.of_N (bOf (S P) s) in
  TrG P h c cr rs -> r' mod mZ h = c ->
  match rs with [] => 0 <= vv cr r' | r :: _ => r' = 256 * r + cr end ->
  Z.of_N (RloN P) <= r' ->
  1021 ^ Z.of_nat (pred (length rs)) * vv cr r' <= 256 ^ Z.of_nat (pred (length rs)) * (255 * (AP P + 1) + cr) ->
  let Gs := gapsOf P rs in
  let rs' := removelast (trR (KR P) r' (map gz Gs)) in
  let '(Bs, s', n', Ge) := crossSt P s n G Gs in
  (s' <= 2 * LpN (S P))%N /\
  TrG P h c cr rs' /\ length rs' = length rs /\ Forall2 (fun a b => vv cr b = 256 * vv cr a) rs rs' /\
  map Z.of_N (rev Bs) ++ [Z.of_N (6 + 3 * s' + n')] = Z.of_N (6 + 3 * s + n) :: map (fun r => KR P + 6 - 3 * r) rs' /\
  (Z.of_N Ge - Z.of_N (bOf (S P) s')) mod mZ h = c /\
  match rev rs with [] => True | rl :: _ => vv cr (Z.of_N Ge - Z.of_N (bOf (S P) s')) = 1021 * vv cr rl end /\
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> trailR Gs rr) -[tm]->*
  cfgR (ls l0 (btoks Bs)) (N.to_nat n') (enc (phiO (S P) (N.to_nat s'))) (tc t1 *> [S0]^^(N.to_nat Ge) *> rr).
Proof.
  intros Hs r' HI Hr' Haff Hlo Hcap Gs rs'.
  destruct (e18_trail_next rs r' HI Hr' Haff Hlo Hcap) as (HC & HI' & Hlen & HF & Hlast & Hfin).
  pose proof (e9_cross P HP Gs s n G l0 rr Hs HC) as X.
  destruct (crossSt P s n G Gs) as [[[Bs s'] n'] Ge]. destruct X as (Hs' & HR & HB & Run).
  fold r' in HR, HB. split; [exact Hs'|]. split; [exact HI'|]. split; [exact Hlen|]. split; [exact HF|].
  split; [rewrite HB; unfold rs'; f_equal; apply map_ext; intro a; rewrite (KR_KU P HP); reflexivity|].
  rewrite HR. split; [exact Hlast|]. split; [exact Hfin|exact Run].
Qed.
End Next.
