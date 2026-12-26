From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d25_window lin3s6_kd lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c4_gap lin3d40_hp lin3m2_ahalf lin3s3_ret lin3e8_arith lin3e9_unit lin3e9_inv lin3e9_ret lin3e12_ret lin3e11_inv lin3e13_turn lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv lin3e19_cert lin3e19_cycle lin3e20_asc lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Lemma usedF_le4 F s : famOK F -> s <= maxS F -> forall k, k <= s -> usedF F s k <= 4 * k.
Proof.
  intros HF Hs. induction k as [|k IH]; intro Hk; [rewrite usedF_0 by assumption; lia|].
  destruct (usedF_succ F s k HF Hs ltac:(lia)) as (cc & _ & E & Hc). specialize (IH ltac:(lia)). lia.
Qed.
Lemma Geo_snoc cr : forall rs x, Geo cr rs -> (rs <> [] -> (256 * vv cr x = 1021 * vv cr (last rs 0%Z))%Z) ->
  Geo cr (rs ++ [x]).
Proof.
  induction rs as [|r rs IH]; intros x HG Hl; [cbn; auto|].
  destruct rs as [|r2 rs].
  - cbn [app Geo]. split; [apply Hl; discriminate|auto].
  - change ((r :: r2 :: rs) ++ [x]) with (r :: ((r2 :: rs) ++ [x])).
    destruct HG as [H1 H2]. change ((r2 :: rs) ++ [x]) with (r2 :: (rs ++ [x])).
    split; [exact H1|]. change (r2 :: (rs ++ [x])) with ((r2 :: rs) ++ [x]). apply IH; [exact H2|].
    intros _. apply Hl. discriminate.
Qed.
Lemma F2_last {A} (R : A -> A -> Prop) d : forall l l', Forall2 R l l' -> l <> [] -> R (last l d) (last l' d).
Proof.
  induction 1 as [|a b l l' Hab HF IH]; intro Hne; [contradiction|].
  destruct HF as [|a2 b2 l l' H2 HF]; [exact Hab|].
  change (R (last (a2 :: l) d) (last (b2 :: l') d)). apply IH. discriminate.
Qed.
Lemma rev_hd_last {A} (d : A) : forall l, l <> [] -> exists tl, rev l = last l d :: tl.
Proof.
  intros l Hne. destruct (exists_last Hne) as (l0 & x & ->). rewrite rev_app_distr, last_last. cbn. eauto.
Qed.
Lemma nth_len_last {A} (d : A) : forall l x, nth (length l) (x :: l) d = last (x :: l) d.
Proof.
  induction l as [|y l IH]; intro x; [reflexivity|]. cbn [length]. change (nth (S (length l)) (x :: y :: l) d) with (nth (length l) (y :: l) d).
  rewrite IH. reflexivity.
Qed.
Lemma blk_eq (K : Z) (Ball : list N) X0 rs :
  map Z.of_N Ball = Z.of_N X0 :: map (fun r => (K + 6 - 3 * r)%Z) rs ->
  Ball = X0 :: map (fun r => Z.to_N (K + 6 - 3 * r)) rs.
Proof.
  intro H. apply (f_equal (map Z.to_N)) in H. rewrite map_map in H.
  rewrite (map_ext _ (fun x => x)) in H by (intro; apply N2Z.id). rewrite map_id in H.
  rewrite H. cbn [map]. rewrite N2Z.id, map_map. reflexivity.
Qed.
Lemma gaps_blk P rs : map (fun X => (X - 2)%N) (map (fun r => Z.to_N (KR P + 6 - 3 * r)) rs) = gapsOf P rs.
Proof. unfold gapsOf. rewrite map_map. apply map_ext. intro r. lia. Qed.
Definition reOf (cr rl : Z) : Z := ((1021 * vv cr rl - cr) / 255)%Z.
Lemma reOf_spec cr rl x : vv cr x = (1021 * vv cr rl)%Z -> x = reOf cr rl.
Proof.
  unfold reOf, vv. intro H. replace (1021 * (255 * rl + cr) - cr)%Z with (x * 255)%Z by lia.
  symmetry. apply Z.div_mul. lia.
Qed.
Section Step.
Variables (P0 h : nat) (c c1 kp kc : Z).
Let Pb := S P0.
Let P := (2 * P0 + 2)%nat.
Hypothesis HL : (1400 <= 2 * LpN P)%N.
Hypothesis HW : Wok P h c = true.
Variable cr : Z.
Hypothesis Hcr : (30 * cr = 22185 * (30 * FF P0 - 1) * (17 * c1) - 255 * R30 P0 c1 kp kc (debc P0) 0)%Z.
Hypothesis Hres : ((cr + 255 * c) mod mZ h = 0)%Z.
Hypothesis HU0 : (0 <= U16 P0)%Z.
Hypothesis HP0 : 2 <= P0.
Hypothesis Hdeb : debB P0 = true.
Hypothesis Hcr0 : (0 <= cr)%Z.
Let HP : 1 <= P. Proof. unfold P. lia. Qed.
Definition St26 (lb : side) (X0 : N) (Xs : list N) (Gx : N) (oa ob : option N) (z2 : list lev) (Rt : list run)
  (cf : Q * tape) : Prop :=
  exists Bs2 a Rr, ge2 Bs2 /\ (2 <= a)%N /\ cf = Walk lb (Bs2 ++ rev (X0 :: Xs)) a Rr /\
    gapsR Bs2 ([S0]^^(N.to_nat (a - 2)) *> den Rr 0inf) =
    [S0]^^(N.to_nat Gx) *> den (runsA P oa (runsB P ob (runsZ (Pnx P) z2 Rt))) 0inf.
Definition rzNext (rz : list Z) : list Z :=
  removelast (trR (KR P) (256 * hd 0%Z rz + cr) (map gz (gapsOf P rz))).
Lemma e26_front k0 j Wa rhoa na Wb rhob nb lb (rz : list Z) X0 Xs xm x0 Gx oa ob z2 Rt cf :
  Chunk P0 kp kc Wa rhoa na -> Chunk P0 kp kc Wb rhob nb -> Z.of_nat rhob = (16 * Z.of_nat rhoa + c1)%Z ->
  Z.of_nat rhoa = (256 * x0 + 17 * c1)%Z -> x0 = (256 * xm + 17 * c1)%Z ->
  (0 <= qY P0 c1 kp kc rhoa)%Z -> (qY P0 c1 kp kc rhoa <= 5 * 4 ^ Z.of_nat Pb)%Z ->
  winB Pb k0 j (Z.to_N (qY P0 c1 kp kc rhoa / 2) mod 4 ^ N.of_nat (S j)) = true ->
  St26 (resL (resL lb nb Wb) na Wa) X0 Xs Gx oa ob z2 Rt cf ->
  (2 <= X0)%N -> map (fun X => (X - 2)%N) Xs = gapsOf P rz -> rz <> [] -> TrG P h c cr rz ->
  (30 * hd 0%Z rz = R30 P0 c1 kp kc (debc P0) xm)%Z -> (30 * (Z.of_N X0 - 6) = L30 P0 c1 kp kc x0)%Z ->
  (4096 <= Gx)%N ->
  (1021 * vv cr (last rz 0%Z) <= 255 * (AP P + 1) + cr)%Z ->
  let rz' := rzNext rz in
  let re := reOf cr (last rz 0%Z) in
  let s1 := exS P (Z.to_N re) in
  let n1 := exN P (Z.to_N re) in
  exists Ball X0',
    cf -[tm]->+ Arr lb Ball P s1 n1 (Gx - 4) (den (runsA P oa (runsB P ob (runsZ (Pnx P) z2 Rt))) 0inf) /\
    ge2 Ball /\ rev Ball = X0' :: map (fun r => Z.to_N (KR P + 6 - 3 * r)) rz' /\
    (2 <= X0')%N /\ (30 * (Z.of_N X0' - 6) = L30 P0 c1 kp kc (Z.of_nat rhoa))%Z /\
    TrG P h c cr rz' /\ TrG P h c cr (rz' ++ [re]) /\ length rz' = length rz /\
    (30 * hd 0%Z rz' = R30 P0 c1 kp kc (debc P0) x0)%Z /\
    (s1 <= 2 * LpN (S P))%N /\ (Z.of_N (6 + 3 * s1 + n1) = KR P + 6 - 3 * re)%Z /\
    (Z.of_N (bOf (S P) s1) = KR P - 4 * re)%Z /\ (0 <= re)%Z.
Proof.
  intros Ca Cb Erb Era Ex0 Hq0 Hq5 HWn (Bs2 & a & Rr & HB2 & Ha & -> & EG) HX0 EXs Hne HT E30 EL30 HGx Hcap rz' re s1 n1.
  pose proof HT as (Hres0 & Hrng0 & Hgeo0 & Hnn0).
  assert (Hlast : (0 <= vv cr (last rz 0%Z) /\ Z.of_N (RloN P) <= last rz 0%Z)%Z).
  { destruct (exists_last Hne) as (l0 & x & El). rewrite El, last_last. rewrite El in Hrng0, Hnn0.
    apply Forall_app in Hrng0 as [_ A], Hnn0 as [_ B]. apply Forall_inv in A, B. destruct A as [A _]. split; assumption. }
  destruct Hlast as [Hvl Hrl].
  assert (Hcap19 : (1021 ^ Z.of_nat (pred (length rz)) * (255 * (256 * hd 0%Z rz + cr) + cr)
                    <= 256 ^ Z.of_nat (pred (length rz)) * (255 * (AP P + 1) + cr))%Z).
  { destruct rz as [|rh rt]; [congruence|]. cbn [length pred hd].
    pose proof (geo_nth cr rt rh (length rt) Hgeo0 (le_n _)) as EN. rewrite nth_len_last in EN.
    revert Hcap Hvl EN. generalize (vv cr (last (rh :: rt) 0%Z)). unfold vv.
    assert (HB : (0 < 256 ^ Z.of_nat (length rt))%Z) by (apply Z.pow_pos_nonneg; lia).
    revert HB. generalize (256 ^ Z.of_nat (length rt))%Z (1021 ^ Z.of_nat (length rt))%Z (AP P). clear.
    intros B A ap HB vl Hcap Hvl EN.
    replace (A * (255 * (256 * rh + cr) + cr))%Z with (256 * (A * (255 * rh + cr)))%Z by ring.
    rewrite <- EN. replace (256 * (B * vl))%Z with (B * (256 * vl))%Z by ring.
    apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Hlo : (Z.of_N (RloN P) <= cr + hd 0%Z rz)%Z).
  { destruct rz as [|rh rt]; [congruence|]. cbn [hd]. apply Forall_inv in Hrng0. destruct Hrng0 as [A _]. clear - A Hcr0. lia. }
  destruct (N.to_nat a) as [|[|k]] eqn:Ek; [clear - Ha Ek; lia|clear - Ha Ek; lia|].
  destruct (e19_cycle P0 h c c1 kp kc HL HW cr Hcr Hres HU0 HP0 Hdeb k0 j Wa rhoa na Wb rhob nb lb [] (btoks Bs2)
              (repeat Tp (S k)) (den Rr 0inf) rz X0 Xs xm x0 (btoks_ge2 Bs2 HB2) eq_refl Ca Cb Erb Era Ex0 Hq0 Hq5 HWn
              HX0 EXs Hne HT E30 EL30 Hlo Hcap19) as (ct & sf & inc & HC & Hsf & X).
  cbv zeta in X. fold P in X.
  destruct X as (Er' & Hr'mod & Hhd & E30' & EL30' & X).
  set (gz0 := (Z.of_N X0 - 2 - 4 - Z.of_nat (usedF (FE (S P0) tE) rhoa rhoa) - Z.of_nat (cOv (S P0)) - Z.of_nat (debc P0) - U16 P0)%Z) in *.
  set (r' := (gz0 - Z.of_N (bOf (S P) sf))%Z) in *.
  set (n0 := (N.to_nat inc + (3 + nb))%nat) in *.
  assert (Erz' : removelast (trR (KR P) r' (map gz (gapsOf P rz))) = rz') by (unfold rz', rzNext; rewrite Er'; reflexivity).
  rewrite Erz' in *.
  destruct (crossSt P sf (N.of_nat n0) (N.of_nat (Z.to_nat gz0)) (gapsOf P rz)) as [[[Bs s'] n'] Ge] eqn:ECS.
  destruct X as (Hs' & HT' & Hlen & HF2 & HBl & Hemod & Hev & Run).
  pose proof (lin3e12_ret.crossSt_ge P (gapsOf P rz) sf (N.of_nat n0) (N.of_nat (Z.to_nat gz0))) as HBge.
  rewrite ECS in HBge. cbn [fst] in HBge.
  destruct (rev_hd_last 0%Z rz Hne) as (tl & Erev). rewrite Erev in Hev.
  assert (Ere : (Z.of_N Ge - Z.of_N (bOf (S P) s') = re)%Z) by (apply reOf_spec; exact Hev).
  assert (Hre_lo : (Z.of_N (RloN P) <= re)%Z).
  { rewrite <- Ere. revert Hev Hvl Hrl. unfold vv. generalize (Z.of_N Ge - Z.of_N (bOf (S P) s'))%Z (last rz 0%Z). intros; (clear - Er' Era Erb Ere Ex0 Hcr Hcr0 Hemod Hev Hlo Hr'mod Hres Hrl Hvl P r' re; lia). }
  assert (Hre_hi : (re <= AP P + 1)%Z).
  { rewrite <- Ere. revert Hev Hcap. unfold vv. generalize (Z.of_N Ge - Z.of_N (bOf (S P) s'))%Z (last rz 0%Z). intros; (clear - Er' Era Erb Ere Ex0 Hcap Hcr Hemod Hev Hr'mod Hres P r' re; lia). }
  assert (Hre_rng : RangeZ P re) by (apply RangeZ_of; assumption).
  assert (Hre0 : (0 <= re)%Z) by (clear - Hre_lo; lia).
  assert (Hb : (bOf (S P) s' <= Ge)%N) by (clear - Ere Hre0; lia).
  assert (ErN : (Ge - bOf (S P) s')%N = Z.to_N re) by (clear - Ere Hre0 Hb; lia).
  assert (HLand : LandP P (Ge - bOf (S P) s')).
  { apply (Wok_land P h c); [exact HW| |]; rewrite ErN, Z2N.id by exact Hre0; [rewrite <- Ere; exact Hemod|exact Hre_rng]. }
  destruct (e9_unit P HP s' n' Ge Gx (ls (ls lb []) (btoks Bs))
              (den (runsA P oa (runsB P ob (runsZ (Pnx P) z2 Rt))) 0inf) Hs' Hb HLand HGx) as (Hs1 & _ & HU & HbO & Run2).
  rewrite ErN in Hs1, HU, HbO, Run2. fold s1 n1 in Hs1, HU, HbO, Run2. rewrite Z2N.id in HU, HbO by exact Hre0.
  exists ((6 + 3 * s' + n')%N :: Bs), (6 + 3 * sf + N.of_nat n0)%N.
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]].
  -
    unfold Walk. rewrite Ek, btoks_app.
    unfold lin3w_wipe.CHr in Run. rewrite rs_rep in Run. change (ls lb []) with lb in Run, Run2.
    eapply progress_evstep_trans; [exact Run|].
    rewrite walk_blocks by (try reflexivity; exact HB2).
    change (tl0 (repeat Tp (S k))) with (repeat Tp k). rewrite rs_rep.
    replace k with (N.to_nat (a - 2)) by (clear - Ek; lia). rewrite EG.
    unfold Arr. change (btoks ((6 + 3 * s' + n')%N :: Bs)) with ([2; N.to_nat (6 + 3 * s' + n')] ++ btoks Bs).
    rewrite ls_app3. replace (N.to_nat (6 + 3 * s' + n')) with (6 + 3 * N.to_nat s' + N.to_nat n') by (clear; lia).
    exact Run2.
  - constructor; [clear; lia|exact HBge].
  - apply (blk_eq (KR P)). cbn [rev]. rewrite map_app. cbn [map]. exact HBl.
  - clear. lia.
  - exact EL30'.
  - exact HT'.
  -
    destruct HT' as (T1 & T2 & T3 & T4).
    split; [|split; [|split]]; try (apply Forall_app; split; [assumption|constructor; [|constructor]]).
    + rewrite <- Ere. exact Hemod.
    + exact Hre_rng.
    + apply Geo_snoc; [exact T3|]. intros _.
      assert (Hne' : rz <> []) by exact Hne.
      pose proof (F2_last (fun a b => vv cr b = (256 * vv cr a)%Z) 0%Z rz rz' HF2 Hne') as EL. cbv beta in EL.
      rewrite EL. rewrite <- Ere at 1. rewrite Hev. ring.
    + cbv beta. rewrite <- Ere, Hev. clear - Hvl. lia.
  - exact Hlen.
  - rewrite Hhd. exact E30'.
  - exact Hs1.
  - rewrite (KR_KU P HP). clear - HU. lia.
  - exact HbO.
  - exact Hre0.
Qed.
Variable XF : nat -> N -> N -> N -> list N -> option (list N * N * N * N).
Hypothesis XF_ok : forall P s n G Gs Bs s' n' Ge,
  XF P s n G Gs = Some (Bs, s', n', Ge) -> Crosses P s n G Gs Bs s' n' Ge.
Variables fs fu fc : nat.
Definition UK : Z := (lin3d25_window.UoN P + lin3s6_kd.KdC P)%Z.
Definition B2 : Z := (KR P + Z.max 0 UK + 4200)%Z.
Definition Broom : Z := (B2 + 4 * Z.of_N (LpN (PEof P)))%Z.
Definition fB (r : Z) : N := Z.to_N (KR P + 6 - 3 * r).
Definition chunk6 : Type := (list ps * nat * nat * list ps * nat * nat)%type.
Fixpoint ResOK (k0 j : nat) (xm x0 : Z) (chs : list chunk6) : Prop :=
  match chs with
  | [] => True
  | (Wa, rhoa, na, Wb, rhob, nb) :: chs' =>
    Chunk P0 kp kc Wa rhoa na /\ Chunk P0 kp kc Wb rhob nb /\ Z.of_nat rhob = (16 * Z.of_nat rhoa + c1)%Z /\
    Z.of_nat rhoa = (256 * x0 + 17 * c1)%Z /\ x0 = (256 * xm + 17 * c1)%Z /\
    (0 <= qY P0 c1 kp kc rhoa)%Z /\ (qY P0 c1 kp kc rhoa <= 5 * 4 ^ Z.of_nat Pb)%Z /\
    winB Pb k0 j (Z.to_N (qY P0 c1 kp kc rhoa / 2) mod 4 ^ N.of_nat (S j)) = true /\
    ResOK k0 j x0 (Z.of_nat rhoa) chs'
  end.
Fixpoint resS26 (lb : side) (chs : list chunk6) : side :=
  match chs with
  | [] => lb
  | (Wa, rhoa, na, Wb, rhob, nb) :: chs' => resL (resL (resS26 lb chs') nb Wb) na Wa
  end.
End Step.
