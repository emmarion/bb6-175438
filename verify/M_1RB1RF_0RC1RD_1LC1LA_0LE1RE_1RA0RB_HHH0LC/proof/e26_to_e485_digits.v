(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb d0_to_e12_ret d31_to_e16_pi d40_to_r20_jumpc
 e16_to_e16_chk e17_to_f74_low e19_to_e21_chk e22_aend_to_aend m1_to_m2_reent.
From L3 Require lin3c4_gap lin3e35_kap.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e26_step.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3c4_gap lin3d40_hp lin3m2_ahalf lin3s3_ret lin3e8_arith lin3e9_unit
 lin3e9_inv lin3e9_ret lin3e12_ret lin3e11_inv lin3e13_turn lin3e16_child lin3e16_turn lin3e18_geo lin3e18_inv lin3e19_cert lin3e19_cycle lin3e20_asc
 lin3e20_zone.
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
  { rewrite <- Ere. revert Hev Hvl Hrl. unfold vv. generalize (Z.of_N Ge - Z.of_N (bOf (S P) s'))%Z (last rz 0%Z). intros; (clear - Hev Hrl Hvl P gz0; lia). }
  assert (Hre_hi : (re <= AP P + 1)%Z).
  { rewrite <- Ere. revert Hev Hcap. unfold vv. generalize (Z.of_N Ge - Z.of_N (bOf (S P) s'))%Z (last rz 0%Z). intros; (clear - Hcap Hev P gz0; lia). }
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
End lin3e26_step.

Module lin3e30_gen.
Import lin3e16_turn lin3e16_chk lin3e21_res lin3e21_chk lin3e26_step.
Section Res.
Variables (P j k0 : nat) (d G0 : N) (n m : nat) (kc : Z).
Hypothesis HB : resB P j k0 d G0 n m kc = true.
Definition chk6 (a : nat) : chunk6 :=
  (Wk P d G0 a, rk P d G0 a, nk P d G0 a, Wk P d G0 (S a), rk P d G0 (S a), nk P d G0 (S a)).
Fixpoint chks (a cnt : nat) : list chunk6 := match cnt with O => [] | S c => chk6 a :: chks (S (S a)) c end.
Lemma ResOK_res : forall cnt a, 4 <= a -> a + 2 * cnt <= m + 2 ->
  ResOK P (c1Z P d kc) (kpZ P kc) kc k0 j (Z.of_nat (rk P d G0 (a - 4))) (Z.of_nat (rk P d G0 (a - 2))) (chks a cnt).
Proof.
  induction cnt as [|cnt IH]; intros a Ha Hm; [exact I|].
  cbn [chks]. unfold chk6. cbn [ResOK].
  destruct (resB_e19 P j k0 d G0 n m kc HB a ltac:(lia)) as (Ca & Cb & Erb & Hq0 & Hq5 & HW & E2 & E4).
  split; [exact Ca|]. split; [exact Cb|]. split; [exact Erb|]. split; [exact (E2 ltac:(lia))|].
  split; [exact (E4 Ha)|]. split; [exact Hq0|]. split; [exact Hq5|]. split; [exact HW|].
  specialize (IH (S (S a)) ltac:(lia) ltac:(lia)).
  replace (S (S a) - 4) with (a - 2) in IH by lia. replace (S (S a) - 2) with a in IH by lia. exact IH.
Qed.
End Res.
Lemma U16_fast P0 : U16 P0 = U16c P0 4.
Proof. unfold U16. rewrite U16c_eq. reflexivity. Qed.
End lin3e30_gen.

Module lin3e35_cst.
Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3s7_blk lin3r20_round lin3e9_unit lin3e9_inv lin3e16_child lin3e16_turn lin3e16_chk
 lin3e21_pass lin3e21_res lin3e30_gen lin3e35_kap.
Lemma cellsW_le w : (cellsW w <= 3 * N.of_nat (length w))%N.
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Lemma kapG_le c n : (kapG c n <= 3 * N.of_nat n)%N.
Proof. unfold kapG. pose proof (cellsW_le (blkN n (LpN n - c))) as H. rewrite blkN_length in H. exact H. Qed.
Local Open Scope Z_scope.
Lemma cells0_gen n : (1 <= n)%nat -> N.of_nat (cellsFN (FO n t1) 0) = (14 + 6 * N.of_nat n + kapG 1 n)%N.
Proof.
  intro Hn. rewrite (cells_fam (FO n t1) 0 (or_intror eq_refl) (N.le_0_l _)).
  unfold hdF, rrF, gB, kapG. cbn [isOdd levF baseF tlen tc length N.eqb]. lia.
Qed.
Theorem UoN_gen n : (1 <= n)%nat ->
  lin3d25_window.UoN n = 6 * Z.of_N (LpN n) - 4 + Z.of_N (kapG 1 n) - Z.of_N (kapG 3 n).
Proof.
  intro Hn. pose proof (LpN_ge5 n Hn) as H5. pose proof (cells0_gen n Hn) as E0. pose proof (cells_sc n Hn) as E1.
  pose proof (kapG_le 3 n) as Hk. pose proof (LpN_lin n) as Hl. rewrite kap_kapG in E1.
  unfold lin3d25_window.UoN, usedFN. rewrite N.sub_diag. unfold scN in E1.
  revert E0 E1. generalize (cellsFN (FO n t1) 0), (cellsFN (FO n t1) (2 * LpN n - 2)). intros a b E0 E1. lia.
Qed.
Lemma SWQ_gen n : N.of_nat (lin3s6_kd.SWQ n) = kapG 1 n.
Proof.
  unfold lin3s6_kd.SWQ. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, blkFast_eq, lin3e0_fastphi.LpF_eq.
  apply dsum_dg.
Qed.
Lemma pow_L q : 2 ^ Z.of_nat (2 * q + 3) = 6 * Z.of_N (LpN q) + 2.
Proof.
  induction q as [|q IH]; [reflexivity|]. rewrite LpN_S.
  replace (Z.of_nat (2 * S q + 3)) with (Z.of_nat (2 * q + 3) + 2) by lia. rewrite Z.pow_add_r by lia. lia.
Qed.
Theorem KdC_gen n : (1 <= n)%nat ->
  lin3s6_kd.KdC n = 2 * Z.of_N (LpN n) - 2 * Z.of_nat n + 2 - Z.of_N (kapG 1 n).
Proof.
  intro Hn. destruct n as [|p]; [lia|]. unfold lin3s6_kd.KdC, lin3s6_kd.geoK.
  rewrite Z.shiftl_1_l, pow_L. pose proof (SWQ_gen (S p)) as E.
  change (lin3s6_kd.SWQ 1) with 2%nat.
  replace (6 * Z.of_N (LpN (S p)) + 2 - 32) with ((2 * Z.of_N (LpN (S p)) - 10) * 3) by lia.
  rewrite Z.div_mul by lia. lia.
Qed.
Theorem cO_gen n : (1 <= n)%nat -> cO n (s0N n) = 6 * Z.of_nat n + 11 + Z.of_N (kapG 3 n).
Proof.
  intro Hn. pose proof (LpN_ge5 n Hn) as H5. unfold cO, s0N, phiON.
  destruct (N.eqb_spec (2 * LpN n - 2) 0); [lia|]. destruct (N.leb_spec (2 * LpN n - 2) (LpN n)); [lia|].
  rewrite blkFast_eq, rl_enc. cbn [dsum length]. rewrite dsum_app, length_app, len_dg, blkN_length. cbn [dsum length].
  replace (2 * LpN n - 2 - LpN n - 1)%N with (LpN n - 3)%N by lia.
  pose proof (dsum_dg (blkN n (LpN n - 3))) as E. unfold kapG. lia.
Qed.
Theorem psiE_gen n : psi (FE (S n) tE) 0 = - (6 * Z.of_nat n + 16 + Z.of_N (kapG 1 n)).
Proof.
  unfold psi. pose proof (cells_fam (FE (S n) tE) 0 (or_introl eq_refl) (N.le_0_l _)) as E.
  unfold hdF, rrF, gB in E. cbn [isOdd levF baseF tlen tc length blkN N.eqb] in E. cbv zeta in E.
  cbn [cellsW ccl] in E. unfold kapG. lia.
Qed.
Theorem psiO_gen n : psi (FO n tE) 0 = - (6 * Z.of_nat n + 13 + Z.of_N (kapG 1 n)).
Proof.
  unfold psi. pose proof (cells_fam (FO n tE) 0 (or_introl eq_refl) (N.le_0_l _)) as E.
  unfold hdF, rrF, gB in E. cbn [isOdd levF baseF tlen tc length N.eqb] in E. unfold kapG. lia.
Qed.
Theorem cQ_gen n : (1 <= n)%nat -> Z.of_nat (cQ (S n)) = Z.of_N (kapG 3 n) + 3 - Z.of_N (kapG 2 n).
Proof.
  intro Hn. pose proof (cQ_cells n Hn) as E. pose proof (cells_sc n Hn) as E1. pose proof (cells_sc1 n Hn) as E2.
  unfold kapG. unfold kap in E1. revert E E1 E2.
  generalize (cellsFN (FO n t1) (scN n + 1)), (cellsFN (FO n t1) (scN n)), (cQ (S n)),
    (cellsW (blkN n (LpN n - 3))), (cellsW (blkN n (LpN n - 2))). intros a b c x y E E1 E2. lia.
Qed.
Theorem cOv_gen n : (Z.of_nat (lin3m2_ahalf.cOv (S n)) + Z.of_N (kapG 1 n) = 2 + Z.of_N (kapG 1 (S n))).
Proof.
  destruct (lin3m2_ahalf.cOv_spec (S n)) as [_ HO]. apply roundT_cells in HO. rewrite !rl_enc in HO.
  unfold phiE in HO. cbn [dsum length tlen tc] in HO. rewrite !dsum_app, !length_app, !len_dg in HO. cbn [dsum length] in HO.
  pose proof (blkN_eq (S n) 0) as B0. pose proof (blkN_eq (S n) (Lp (S n) - 1)) as B1.
  pose proof (LpN_eq (S n)) as EL. pose proof (LpN_pos (S n)) as HLp.
  replace (N.of_nat (Lp (S n) - 1)) with (LpN (S n) - 1)%N in B1 by lia. change (N.of_nat 0) with 0%N in B0.
  rewrite <- B0, <- B1 in HO. rewrite !blkN_length in HO.
  pose proof (dsum_dg (blkN (S n) 0)) as D0. pose proof (dsum_dg (blkN (S n) (LpN (S n) - 1))) as D1.
  unfold kapG. set (w1 := blkN (S n) (LpN (S n) - 1)) in *.
  cbn [blkN N.eqb] in D0. cbv zeta in D0. cbn [cellsW ccl] in D0.
  cbn [blkN N.eqb] in HO. cbv zeta in HO. lia.
Qed.
Lemma LpN_ge21 k : (2 <= k)%nat -> (21 <= LpN k)%N.
Proof. intro H. destruct k as [|[|k]]; try lia. rewrite !LpN_S. pose proof (LpN_pos k). lia. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let k := (ka - 1)%nat.
Let P0 := P0K ka.
Let P := PK ka.
Let l := lK ka.
Lemma P0_l : N.of_nat P0 = (23 * l + 4)%N.
Proof. unfold P0, P0K, l. lia. Qed.
Lemma l_ge : (21 <= l)%N.
Proof. unfold l, lK. apply LpN_ge21. lia. Qed.
Lemma P0_ge : (487 <= P0)%nat.
Proof. pose proof P0_l. pose proof l_ge. lia. Qed.
Theorem kap1_PbK : kapG 1 (S P0) = N.of_nat (S P0).
Proof.
  pose proof P0_l as E. unfold l, lK in E. fold k in E. assert (Hk2 : (2 <= k)%nat) by (unfold k; lia).
  rewrite (kapB_fam k 1 (S P0) 1) by lia.
  rewrite tail1 by lia. pose proof (LpN_lin k). lia.
Qed.
Theorem AP_K : AP P = 6 * Z.of_N (LpN P) - 3 * Z.of_nat P - 10.
Proof. rewrite (AP_closed P ltac:(unfold P, PK; lia)). unfold P. rewrite (kap_K ka Hk). lia. Qed.
Theorem KU_K : KU P = 24 * Z.of_N (LpN P) - 9 * Z.of_nat P - 4.
Proof. rewrite (KU_closed P ltac:(unfold P, PK; lia)). unfold P. rewrite (kap_K ka Hk). lia. Qed.
Theorem KR_K : KR P = 24 * Z.of_N (LpN P) - 9 * Z.of_nat P - 4.
Proof. rewrite (KR_KU P ltac:(unfold P, PK; lia)). exact KU_K. Qed.
Theorem cQ_K : cQ (S P) = 4%nat.
Proof.
  pose proof (cQ_gen P ltac:(unfold P, PK; lia)) as E. unfold P in E.
  rewrite (kap2_K ka Hk), <- kap_kapG, (kap_K ka Hk) in E. unfold P. lia.
Qed.
Theorem psiE_K : psi (FE (S P0) tE) 0 = - (7 * Z.of_nat (S P0) + 12).
Proof. rewrite psiE_gen. unfold P0. rewrite (kap1_P0K ka Hk). lia. Qed.
Theorem psiO_K : psi (FO (S P) tE) 0 = - (7 * Z.of_nat (S P) + 14).
Proof. rewrite psiO_gen. unfold P. rewrite (kap1_qK ka Hk). lia. Qed.
Theorem cOv_K : lin3m2_ahalf.cOv (S P0) = 0%nat.
Proof. pose proof (cOv_gen P0) as E. rewrite kap1_PbK in E. unfold P0 in *. rewrite (kap1_P0K ka Hk) in E. lia. Qed.
Theorem UoP0_K : lin3d25_window.UoN P0 = 6 * Z.of_N (LpN P0) - 2.
Proof.
  rewrite (UoN_gen P0 ltac:(pose proof P0_ge; lia)). unfold P0. rewrite (kap1_P0K ka Hk), (kap3_P0K ka Hk). lia.
Qed.
Theorem UoP_K : lin3d25_window.UoN P = 6 * Z.of_N (LpN P) - 6.
Proof.
  rewrite (UoN_gen P ltac:(unfold P, PK; lia)). unfold P. rewrite (kap1_K ka Hk), <- kap_kapG, (kap_K ka Hk). lia.
Qed.
Theorem KdP0_K : lin3s6_kd.KdC P0 = 2 * Z.of_N (LpN P0) - 3 * Z.of_nat P0 - 1.
Proof. rewrite (KdC_gen P0 ltac:(pose proof P0_ge; lia)). unfold P0. rewrite (kap1_P0K ka Hk). lia. Qed.
Theorem KdP_K : lin3s6_kd.KdC P = 2 * Z.of_N (LpN P) - 3 * Z.of_nat P + 2.
Proof. rewrite (KdC_gen P ltac:(unfold P, PK; lia)). unfold P. rewrite (kap1_K ka Hk). lia. Qed.
Theorem UK_K : lin3d25_window.UoN P + lin3s6_kd.KdC P = 8 * Z.of_N (LpN P) - 3 * Z.of_nat P - 4.
Proof. rewrite UoP_K, KdP_K. lia. Qed.
Theorem U16_K : U16 P0 = 8 * Z.of_N (LpN P0) - 3 * Z.of_nat P0 + 1.
Proof.
  rewrite U16_fast. unfold U16c. rewrite lin3s9_uo.UoQ_eq, UoP0_K, KdP0_K. lia.
Qed.
Theorem hu_K : 0 <= U16 P0.
Proof. rewrite U16_K. pose proof (LpN_lin P0). lia. Qed.
Theorem Cz_K : Cz P0 = 6 * Z.of_N (LpN P0) - 3 * Z.of_nat P0 - 9.
Proof.
  unfold Cz. rewrite (cO_gen P0 ltac:(pose proof P0_ge; lia)). unfold P0. rewrite (kap3_P0K ka Hk).
  unfold s0N. pose proof (LpN_lin (P0K ka)). lia.
Qed.
Theorem psiPE_K : psi (FE (2 * S P + 2) tE) 0 = - (7 * Z.of_nat (2 * S P + 2) + 8).
Proof.
  replace (2 * S P + 2)%nat with (S (2 * S P + 1)) by lia. rewrite psiE_gen. unfold P. rewrite (kap1_PE1K ka Hk). lia.
Qed.
Theorem cOvPE_K : lin3m2_ahalf.cOv (2 * S P + 2) = 4%nat.
Proof.
  pose proof (cOv_gen (2 * S P + 1)) as E. replace (S (2 * S P + 1)) with (2 * S P + 2)%nat in E by lia.
  unfold P in *. rewrite (kap1_PE1K ka Hk), (kap1_PEK ka Hk) in E. lia.
Qed.
End Kappa.
Theorem U16_gen n : (1 <= n)%nat -> U16 n = 8 * Z.of_N (LpN n) - 2 * Z.of_nat n + 2 - Z.of_N (kapG 3 n).
Proof.
  intro Hn. rewrite U16_fast. unfold U16c. rewrite lin3s9_uo.UoQ_eq, (UoN_gen n Hn), (KdC_gen n Hn). lia.
Qed.
Theorem hu_gen n : (1 <= n)%nat -> 0 <= U16 n.
Proof. intro Hn. rewrite (U16_gen n Hn). pose proof (kapG_le 3 n). pose proof (LpN_lin n). lia. Qed.
Theorem hu16c_gen n : (1 <= n)%nat -> 0 <= U16c n 4.
Proof. intro Hn. rewrite <- U16_fast. exact (hu_gen n Hn). Qed.
End lin3e35_cst.

Module lin3e35_hcr.
Import lin3b1_jump lin3s7_blk lin3e9_inv lin3e16_child lin3e16_turn lin3e19_cert lin3e21_res lin3e35_kap lin3e35_cst.
Definition dK (ka : nat) : N := (30 * 2 ^ N.of_nat (PbK ka) + 505 * 4 ^ N.of_nat ka - 16)%N.
Definition crK (ka : nat) : Z := (1020 * 2 ^ Z.of_nat (PbK ka) + 17170 * 4 ^ Z.of_nat ka - 1819)%Z.
Local Open Scope Z_scope.
Lemma dK_Z ka : Z.of_N (dK ka) = 30 * 2 ^ Z.of_nat (PbK ka) + 505 * 4 ^ Z.of_nat ka - 16.
Proof.
  unfold dK. pose proof (N.pow_nonzero 4 (N.of_nat ka) ltac:(lia)) as H4.
  rewrite N2Z.inj_sub by lia. rewrite N2Z.inj_add, !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z. reflexivity.
Qed.
Lemma pow4_L n : 4 ^ Z.of_nat (S n) = 3 * Z.of_N (LpN n) + 1.
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite LpN_S.
  replace (Z.of_nat (S (S n))) with (Z.succ (Z.of_nat (S n))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma lK_Z ka : (1 <= ka)%nat -> 4 ^ Z.of_nat ka = 3 * Z.of_N (lK ka) + 1.
Proof. intro H. unfold lK. replace ka with (S (ka - 1)) at 1 by lia. apply pow4_L. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P0 := P0K ka.
Lemma P0_Z : Z.of_nat P0 = 23 * Z.of_N (lK ka) + 4.
Proof. unfold P0, P0K. lia. Qed.
Theorem V0_K : V0 P0 = 6 * Z.of_nat P0 + 14.
Proof. unfold V0. rewrite pow4_L. unfold P0. rewrite (Cz_K ka Hk). lia. Qed.
Theorem c1Z_K kc : c1Z P0 (dK ka) kc =
  20 * 2 ^ Z.of_nat (PbK ka) + 1010 * Z.of_N (lK ka) + 326 - 5 * (2 * Z.of_nat P0 + 2 + kc).
Proof.
  unfold c1Z. rewrite V0_K, dK_Z, (lK_Z ka ltac:(lia)).
  match goal with |- ?a / 3 = ?b => replace a with (b * 3) by lia end. apply Z.div_mul. lia.
Qed.
Theorem hcr_K kc : debc P0 = 4%nat ->
  30 * crK ka = 22185 * (30 * FF P0 - 1) * (17 * c1Z P0 (dK ka) kc)
                - 255 * R30 P0 (c1Z P0 (dK ka) kc) (kpZ P0 kc) kc (debc P0) 0.
Proof.
  intro Hd. rewrite Hd, c1Z_K. unfold R30, KK, L30, PO30, CD15, kpZ. cbv zeta.
  pose proof (psiO_K ka Hk) as EO. pose proof (cQ_K ka Hk) as EQ. unfold PK in EO, EQ. fold P0 in EO, EQ.
  rewrite EO, EQ. unfold P0. rewrite (psiE_K ka Hk), (cOv_K ka Hk), (U16_K ka Hk), uE_zero. fold P0.
  assert (HF : FF P0 = 4 * (3 * Z.of_N (LpN P0) + 1)).
  { unfold FF. replace (Z.of_nat (P0 + 2)) with (Z.succ (Z.of_nat (S P0))) by lia. rewrite Z.pow_succ_r by lia. rewrite pow4_L. reflexivity. }
  rewrite HF. unfold crK. rewrite (lK_Z ka ltac:(lia)).
  replace (Z.of_nat (S (2 * P0 + 2))) with (2 * Z.of_nat P0 + 3) by lia.
  replace (Z.of_nat (S P0)) with (Z.of_nat P0 + 1) by lia.
  rewrite P0_Z. change (Z.of_nat 0) with 0. change (Z.of_nat 4) with 4.
  generalize (2 ^ Z.of_nat (PbK ka)), (Z.of_N (LpN P0)), (Z.of_N (lK ka)). intros W L0 l. ring.
Qed.
Theorem hcr0_K : 0 <= crK ka.
Proof.
  unfold crK. pose proof (Z.pow_nonneg 2 (Z.of_nat (PbK ka)) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat ka) ltac:(lia) ltac:(lia)). lia.
Qed.
End Kappa.
End lin3e35_hcr.

Module lin3e35_wok.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e35_cst lin3e35_hcr.
Local Open Scope N_scope.
Fixpoint altT (t : list ps) (m : nat) : list ps := match m with O => t | S m' => pB :: pD :: altT t m' end.
Lemma altT_len t : forall m, length (altT t m) = (2 * m + length t)%nat.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [altT length]. rewrite IH. lia. Qed.
Lemma altT_ne t m : t <> [] -> altT t m <> [].
Proof. destruct m; [auto|discriminate]. Qed.
Lemma altT_rl t : t <> [] -> forall m, removelast (altT t m) = altT (removelast t) m.
Proof.
  intros Ht. induction m as [|m IH]; [reflexivity|]. cbn [altT].
  pose proof (altT_ne t m Ht) as Hne. destruct (altT t m) as [|x v] eqn:E; [contradiction|].
  cbn [removelast]. cbn [removelast] in IH. rewrite <- IH. reflexivity.
Qed.
Lemma altT_app t v : forall m, altT t m ++ v = altT (t ++ v) m.
Proof. induction m as [|m IH]; [reflexivity|]. cbn [altT app]. rewrite IH. reflexivity. Qed.
Lemma altT_NF t : NF t -> forall m, NF (altT t m).
Proof. intros Ht. induction m as [|m IH]; [exact Ht|]. cbn [altT]. repeat constructor. exact IH. Qed.
Lemma altT_last t : t <> [] -> forall m, lastP (altT t m) = lastP t.
Proof.
  intros Ht. induction m as [|m IH]; [reflexivity|]. cbn [altT].
  rewrite lastP_cons by discriminate. rewrite lastP_cons by (apply altT_ne; exact Ht). exact IH.
Qed.
Lemma altT_Tv t : forall m, 15 * Tv (altT t m) + 32 * 4 ^ N.of_nat (length t) = 15 * Tv t + 32 * 4 ^ N.of_nat (2 * m + length t).
Proof.
  induction m as [|m IH]; [reflexivity|]. cbn [altT Tv tdg length]. rewrite altT_len.
  replace (N.of_nat (S (S (2 * m + length t)))) with (N.succ (N.succ (N.of_nat (2 * m + length t)))) by lia.
  replace (N.of_nat (2 * S m + length t)) with (N.succ (N.succ (N.of_nat (2 * m + length t)))) by lia.
  rewrite !N.pow_succ_r'. lia.
Qed.
Lemma okS_len : forall w l s, okS w = Some (l, s) -> l = LpN (length w).
Proof.
  induction w as [|x w IH]; intros l s H; [cbn in H; injection H as <- _; reflexivity|].
  cbn [okS] in H. destruct (okS w) as [[l0 s0]|]; [|discriminate]. specialize (IH l0 s0 eq_refl). subst l0.
  cbn [length]. rewrite LpN_S.
  destruct x; try (destruct w; [|discriminate]); try (destruct (1 <=? s0)); try discriminate; injection H as <- _; reflexivity.
Qed.
Lemma okS_alt t l s : okS t = Some (l, s) -> forall m, exists s', okS (altT t m) = Some (LpN (length (altT t m)), s') /\ s <= s'.
Proof.
  intros Ht. induction m as [|m (s1 & E & Hs)].
  - exists s. cbn [altT]. rewrite Ht, (okS_len t l s Ht). split; [reflexivity|lia].
  - cbn [altT okS length]. rewrite E. eexists. split; [rewrite !LpN_S; reflexivity|]. pose proof (LpN_pos (length (altT t m))). lia.
Qed.
Lemma Tv_ub w : Tv w + 4 <= 4 ^ N.of_nat (S (length w)).
Proof.
  induction w as [|x w IH]; [cbn; lia|]. cbn [Tv length].
  replace (N.of_nat (S (S (length w)))) with (N.succ (N.of_nat (S (length w)))) by lia. rewrite N.pow_succ_r'.
  assert (tdg x <= 3) by (destruct x; cbn; lia). nia.
Qed.
Lemma Wok_word P h c om l1 s1 l2 s2 : (1 <= h)%nat -> (h <= P)%nat -> (c mod 4 = 1)%Z ->
  Z.to_N ((AP P - (c - c mod 4)) mod mZ h) = Tv om -> NF om -> length om = h -> lastP om = pD ->
  okS om = Some (l1, s1) -> okS (removelast om ++ [pC; pC]) = Some (l2, s2) ->
  N.of_nat (P - h) <= s1 -> N.of_nat (P - h) <= s2 -> Wok P h c = true.
Proof.
  intros H1 H2 Hc HY Hn Hl Hla E1 E2 Hs1 Hs2. unfold Wok. cbv zeta. rewrite HY, <- Hl, (lowW_Tv om Hn), Hla.
  cbn [outP]. rewrite E1, E2, Tv_mod4, Hl.
  rewrite (proj2 (Nat.leb_le _ _) H1), (proj2 (Nat.leb_le _ _) H2), (proj2 (Z.eqb_eq _ _) Hc).
  rewrite (proj2 (N.leb_le _ _) Hs1), (proj2 (N.leb_le _ _) Hs2). reflexivity.
Qed.
Lemma Ym_c A Y h : (A mod 4 = 0)%Z -> (Y mod 4 = 0)%Z -> (0 <= Y < mZ h)%Z ->
  (((A + 1 - Y) mod mZ h) mod 4 = 1 /\
   (A - ((A + 1 - Y) mod mZ h - ((A + 1 - Y) mod mZ h) mod 4)) mod mZ h = Y)%Z.
Proof.
  intros HA HY Hb. pose proof (mZ_pos h) as Hm.
  assert (E4 : (((A + 1 - Y) mod mZ h) mod 4 = 1)%Z).
  { rewrite mod_mZ_4. rewrite (Z.div_mod A 4), (Z.div_mod Y 4), HA, HY by lia.
    replace (4 * (A / 4) + 0 + 1 - (4 * (Y / 4) + 0))%Z with (1 + (A / 4 - Y / 4) * 4)%Z by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  split; [exact E4|]. rewrite E4.
  replace (A - ((A + 1 - Y) mod mZ h - 1))%Z with (A + 1 - (A + 1 - Y) mod mZ h)%Z by lia.
  rewrite Zminus_mod_idemp_r. replace (A + 1 - (A + 1 - Y))%Z with Y by lia. apply Z.mod_small. exact Hb.
Qed.
Definition hK (ka : nat) : nat := if Nat.odd ka then (ka + 4)%nat else (ka + 5)%nat.
Definition omK (ka : nat) : list ps :=
  if Nat.odd ka then lin3k_phi.pA :: pC :: pD :: altT [pB; pD] (Nat.div2 ka)
  else lin3k_phi.pA :: pD :: lin3k_phi.pA :: altT [pB; pD] (Nat.div2 ka).
Definition clK (ka : nat) : Z := ((AP (PK ka) + 1 - Z.of_N (Tv (omK ka))) mod mZ (hK ka))%Z.
Lemma omK_len ka : length (omK ka) = hK ka.
Proof.
  unfold omK, hK. destruct (Nat.odd ka) eqn:E; cbn [length]; rewrite altT_len; cbn [length].
  - apply Nat.odd_spec in E. destruct E as [m ->]. replace (2 * m + 1)%nat with (S (2 * m)) by lia.
    rewrite Nat.div2_succ_double. lia.
  - assert (Ev : Nat.even ka = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
    apply Nat.even_spec in Ev. destruct Ev as [m ->]. rewrite Nat.div2_double. lia.
Qed.
Lemma omK_NF ka : NF (omK ka).
Proof. unfold omK. destruct (Nat.odd ka); repeat constructor; apply altT_NF; repeat constructor. Qed.
Lemma omK_last ka : lastP (omK ka) = pD.
Proof.
  unfold omK. destruct (Nat.odd ka); repeat (rewrite lastP_cons by (try discriminate; apply altT_ne; discriminate));
    rewrite altT_last by discriminate; reflexivity.
Qed.
Lemma omK_Tv ka : 15 * Tv (omK ka) + 32 = (if Nat.odd ka then 12608 else 49472) * 4 ^ N.of_nat ka.
Proof.
  unfold omK. destruct (Nat.odd ka) eqn:E.
  - apply Nat.odd_spec in E. destruct E as [m ->]. replace (2 * m + 1)%nat with (S (2 * m)) at 1 by lia.
    rewrite Nat.div2_succ_double. cbn [Tv tdg length]. rewrite altT_len. cbn [length].
    pose proof (altT_Tv [pB; pD] m) as T. cbn [Tv tdg length] in T. change (4 ^ N.of_nat 2) with 16 in T.
    change (4 ^ N.of_nat 1) with 4 in T.
    replace (N.of_nat (S (S (S (2 * m + 2))))) with (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * m + 1)))))) by lia.
    replace (N.of_nat (S (S (2 * m + 2)))) with (N.succ (N.succ (N.succ (N.of_nat (2 * m + 1))))) by lia.
    replace (N.of_nat (S (2 * m + 2))) with (N.succ (N.succ (N.of_nat (2 * m + 1)))) by lia.
    replace (N.of_nat (2 * m + 2)) with (N.succ (N.of_nat (2 * m + 1))) in T by lia.
    rewrite !N.pow_succ_r' in *. lia.
  - assert (Ev : Nat.even ka = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
    apply Nat.even_spec in Ev. destruct Ev as [m ->]. rewrite Nat.div2_double. cbn [Tv tdg length]. rewrite altT_len. cbn [length].
    pose proof (altT_Tv [pB; pD] m) as T. cbn [Tv tdg length] in T. change (4 ^ N.of_nat 2) with 16 in T.
    change (4 ^ N.of_nat 1) with 4 in T.
    replace (N.of_nat (S (S (S (2 * m + 2))))) with (N.succ (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * m))))))) by lia.
    replace (N.of_nat (S (S (2 * m + 2)))) with (N.succ (N.succ (N.succ (N.succ (N.of_nat (2 * m)))))) by lia.
    replace (N.of_nat (S (2 * m + 2))) with (N.succ (N.succ (N.succ (N.of_nat (2 * m))))) by lia.
    replace (N.of_nat (2 * m + 2)) with (N.succ (N.succ (N.of_nat (2 * m)))) in T by lia.
    rewrite !N.pow_succ_r' in *. lia.
Qed.
Lemma okS_D v l s : okS v = Some (l, s) -> okS (pD :: v) = Some (4 * l + 1, s + 3 * l).
Proof. intro H. cbn [okS]. rewrite H. reflexivity. Qed.
Lemma okS_C v l s : okS v = Some (l, s) -> okS (pC :: v) = Some (4 * l + 1, s + 2 * l).
Proof. intro H. cbn [okS]. rewrite H. reflexivity. Qed.
Lemma okS_A v l s : okS v = Some (l, s) -> 1 <= s -> okS (lin3k_phi.pA :: v) = Some (4 * l + 1, s - 1).
Proof. intros H Hs. cbn [okS]. rewrite H. destruct (N.leb_spec 1 s); [reflexivity|lia]. Qed.
Lemma omK_ok ka t : okS t = Some (LpN (length t), 7 + 25 * N.of_nat (length t - 2)) -> (2 <= length t)%nat -> (2 <= ka)%nat ->
  exists l s, okS (if Nat.odd ka then lin3k_phi.pA :: pC :: pD :: altT t (Nat.div2 ka) else lin3k_phi.pA :: pD :: lin3k_phi.pA :: altT t (Nat.div2 ka)) = Some (l, s) /\
              3 * LpN (S ka) <= s.
Proof.
  intros Ht Hlt Hka. destruct (okS_alt t _ _ Ht (Nat.div2 ka)) as (s0 & E0 & Hs0).
  pose proof (altT_len t (Nat.div2 ka)) as EL. set (L := LpN (length (altT t (Nat.div2 ka)))) in *.
  assert (HL : LpN (S ka) <= (if Nat.odd ka then L else 4 * L + 1)).
  { unfold L. rewrite EL. destruct (Nat.odd ka) eqn:E.
    - apply Nat.odd_spec in E. destruct E as [m ->]. replace (2 * m + 1)%nat with (S (2 * m)) by lia.
      rewrite Nat.div2_succ_double.
      replace (2 * m + length t)%nat with ((length t - 2) + S (S (2 * m)))%nat by lia.
      generalize (length t - 2)%nat. induction n as [|n IH]; [apply N.le_refl|]. cbn [Nat.add]. rewrite (LpN_S (n + S (S (2 * m)))). lia.
    - assert (Ev : Nat.even ka = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
      apply Nat.even_spec in Ev. destruct Ev as [m ->]. rewrite Nat.div2_double.
      replace (2 * m + length t)%nat with ((length t - 2) + S (S (2 * m)))%nat by lia.
      generalize (length t - 2)%nat. induction n as [|n IH]; [cbn [Nat.add]; rewrite !LpN_S; lia|].
      cbn [Nat.add]. rewrite (LpN_S (n + S (S (2 * m)))). lia. }
  pose proof (LpN_pos (S ka)) as Hp.
  destruct (Nat.odd ka).
  - pose proof (okS_D _ _ _ E0) as E1. pose proof (okS_C _ _ _ E1) as E2.
    pose proof (okS_A _ _ _ E2 ltac:(lia)) as E3. eexists _, _. split; [exact E3|]. lia.
  - pose proof (okS_A _ _ _ E0 ltac:(lia)) as E1. pose proof (okS_D _ _ _ E1) as E2.
    pose proof (okS_A _ _ _ E2 ltac:(lia)) as E3. eexists _, _. split; [exact E3|]. lia.
Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Let h := hK ka.
Lemma h_bd : (ka + 4 <= h <= ka + 5)%nat.
Proof. unfold h, hK. destruct (Nat.odd ka); lia. Qed.
Lemma P_l : N.of_nat P = 46 * lK ka + 10.
Proof. unfold P, PK, P0K. lia. Qed.
Lemma APmod4 : (AP P mod 4 = 0)%Z.
Proof.
  unfold P. rewrite (AP_K ka Hk). fold P. pose proof P_l as EP.
  assert (EL : exists a, LpN P = 4 * a + 1) by (destruct P as [|p] eqn:E; [lia|]; exists (LpN p); apply LpN_S).
  assert (El : exists b, lK ka = 4 * b + 1).
  { unfold lK. destruct (ka - 1)%nat as [|p] eqn:E; [lia|]. exists (LpN p). apply LpN_S. }
  destruct EL as [a Ea], El as [b Eb]. rewrite Ea.
  replace (6 * Z.of_N (4 * a + 1) - 3 * Z.of_nat P - 10)%Z with ((6 * Z.of_N a - 138 * Z.of_N b - 43) * 4)%Z by lia.
  apply Z.mod_mul. lia.
Qed.
Lemma Y_lt : (0 <= Z.of_N (Tv (omK ka)) < mZ h)%Z.
Proof.
  pose proof (Tv_ub (omK ka)) as H. rewrite omK_len in H. fold h in H. unfold mZ.
  apply N2Z.inj_le in H. rewrite N2Z.inj_add, N2Z.inj_pow, nat_N_Z in H. change (Z.of_N 4) with 4%Z in H. lia.
Qed.
Lemma clK_m4 : (clK ka mod 4 = 1)%Z.
Proof.
  refine (proj1 (Ym_c (AP P) (Z.of_N (Tv (omK ka))) h APmod4 _ Y_lt)).
  pose proof (Tv_mod4 (omK ka)) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_mod in H. exact H.
Qed.
Theorem wok_K : Wok P h (clK ka) = true.
Proof.
  pose proof (omK_ok ka [pB; pD] eq_refl ltac:(cbn; lia) ltac:(lia)) as (l1 & s1 & E1 & Hs1).
  pose proof (omK_ok ka [pB; pC; pC] eq_refl ltac:(cbn; lia) ltac:(lia)) as (l2 & s2 & E2 & Hs2).
  fold (omK ka) in E1.
  assert (HS : N.of_nat (P - h) <= 3 * LpN (S ka)).
  { pose proof P_l as EP. unfold lK in EP. replace (S ka) with (S (S (ka - 1))) by lia. rewrite !LpN_S. lia. }
  apply (Wok_word P h (clK ka) (omK ka) l1 s1 l2 s2).
  - pose proof h_bd. lia.
  - pose proof P_l as EP. pose proof (LpN_lin (ka - 1)) as Hl. unfold lK in EP. pose proof h_bd. lia.
  - exact clK_m4.
  - pose proof (Tv_mod4 (omK ka)) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_mod in H.
    unfold clK. fold P h. rewrite (proj2 (Ym_c (AP P) (Z.of_N (Tv (omK ka))) h APmod4 H Y_lt)). apply N2Z.id.
  - apply omK_NF.
  - apply omK_len.
  - apply omK_last.
  - exact E1.
  - rewrite <- E2. f_equal. unfold omK. destruct (Nat.odd ka).
    + assert (Hne : altT [pB; pD] (Nat.div2 ka) <> []) by (apply altT_ne; discriminate).
      destruct (altT [pB; pD] (Nat.div2 ka)) as [|x v] eqn:E; [contradiction|].
      change (removelast (lin3k_phi.pA :: pC :: pD :: x :: v)) with (lin3k_phi.pA :: pC :: pD :: removelast (x :: v)).
      rewrite <- E, altT_rl by discriminate. cbn [app]. rewrite altT_app. reflexivity.
    + assert (Hne : altT [pB; pD] (Nat.div2 ka) <> []) by (apply altT_ne; discriminate).
      destruct (altT [pB; pD] (Nat.div2 ka)) as [|x v] eqn:E; [contradiction|].
      change (removelast (lin3k_phi.pA :: pD :: lin3k_phi.pA :: x :: v)) with (lin3k_phi.pA :: pD :: lin3k_phi.pA :: removelast (x :: v)).
      rewrite <- E, altT_rl by discriminate. cbn [app]. rewrite altT_app. reflexivity.
  - lia.
  - lia.
Qed.
Lemma pow_divide b x y : (0 <= x <= y)%Z -> (b ^ x | b ^ y)%Z.
Proof. intro H. exists (b ^ (y - x))%Z. rewrite <- Z.pow_add_r by lia. f_equal. lia. Qed.
Lemma res_core : (mZ h | crK ka + 255 * (AP P + 1 - Z.of_N (Tv (omK ka))))%Z /\
                 (mZ h | 15 * (AP P + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z.
Proof.
  pose proof (omK_Tv ka) as EY. pose proof P_l as EP. pose proof (lK_Z ka ltac:(lia)) as Eu.
  pose proof (pow4_L P) as EQ. pose proof (LpN_lin (ka - 1)) as Hl. fold (lK ka) in Hl.
  pose proof h_bd as Hh.
  assert (EM : mZ h = (4 ^ Z.of_nat ka * (if Nat.odd ka then 1024 else 4096))%Z).
  { unfold mZ, h, hK. destruct (Nat.odd ka).
    - replace (Z.of_nat (S (ka + 4))) with (Z.of_nat ka + 5)%Z by lia. rewrite Z.pow_add_r by lia. reflexivity.
    - replace (Z.of_nat (S (ka + 5))) with (Z.of_nat ka + 6)%Z by lia. rewrite Z.pow_add_r by lia. reflexivity. }
  assert (D1 : (mZ h | 2 ^ Z.of_nat (PbK ka))%Z).
  { unfold mZ. change 4%Z with (2 ^ 2)%Z. rewrite <- Z.pow_mul_r by lia. apply pow_divide. unfold PbK, P0K. lia. }
  assert (D2 : (mZ h | 4 ^ Z.of_nat (S P))%Z) by (unfold mZ; apply pow_divide; lia).
  assert (EA : AP P = (6 * Z.of_N (LpN P) - 3 * Z.of_nat P - 10)%Z) by (exact (AP_K ka Hk)).
  rewrite EA. unfold crK.
  revert EY EP Eu EQ EM D1 D2. generalize (mZ h), (2 ^ Z.of_nat (PbK ka))%Z, (4 ^ Z.of_nat (S P))%Z, (Z.of_N (LpN P)).
  intros m W Q L EY EP Eu EQ EM D1 D2.
  destruct (Nat.odd ka); apply (f_equal Z.of_N) in EY; rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in EY.
  - split.
    + replace (1020 * W + 17170 * 4 ^ Z.of_nat ka - 1819 + 255 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))))%Z
        with (1020 * W + 510 * Q - 204 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_add_r; apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
    + replace (15 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
        with (30 * Q - 12 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
  - split.
    + replace (1020 * W + 17170 * 4 ^ Z.of_nat ka - 1819 + 255 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))))%Z
        with (1020 * W + 510 * Q - 204 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_add_r; apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
    + replace (15 * (6 * L - 3 * Z.of_nat P - 10 + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
        with (30 * Q - 12 * m)%Z by lia.
      apply Z.divide_sub_r; [apply Z.divide_mul_r; assumption|apply Z.divide_mul_r, Z.divide_refl].
Qed.
Theorem res_K : ((crK ka + 255 * clK ka) mod mZ h = 0)%Z.
Proof.
  unfold clK. fold P h. pose proof (mZ_pos h) as Hm.
  rewrite Zplus_mod, Zmult_mod_idemp_r, <- Zplus_mod. apply Z.mod_divide; [lia|]. exact (proj1 res_core).
Qed.
Theorem clK_15 : ((15 * clK ka - 107 + 1010 * 4 ^ Z.of_nat ka) mod mZ h = 0)%Z.
Proof.
  unfold clK. fold P h. pose proof (mZ_pos h) as Hm.
  replace (15 * ((AP P + 1 - Z.of_N (Tv (omK ka))) mod mZ h) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z
    with ((- 107 + 1010 * 4 ^ Z.of_nat ka) + 15 * ((AP P + 1 - Z.of_N (Tv (omK ka))) mod mZ h))%Z by lia.
  rewrite Zplus_mod, Zmult_mod_idemp_r, <- Zplus_mod. apply Z.mod_divide; [lia|].
  replace (-107 + 1010 * 4 ^ Z.of_nat ka + 15 * (AP P + 1 - Z.of_N (Tv (omK ka))))%Z
    with (15 * (AP P + 1 - Z.of_N (Tv (omK ka))) - 107 + 1010 * 4 ^ Z.of_nat ka)%Z by lia.
  exact (proj2 res_core).
Qed.
End Kappa.
End lin3e35_wok.

Module lin3e26_chk.
Import lin3b1_jump lin3e8_arith lin3e9_unit lin3e11_inv lin3e18_inv lin3e26_step.
Local Open Scope Z_scope.
Definition nextRs (K cr : Z) (rs : list Z) (grow : bool) : list Z :=
  let rz' := removelast (trR K (256 * hd 0 rs + cr) (map (gOut K) rs)) in
  if grow then rz' ++ [reOf cr (last rs 0)] else rz'.
Lemma nextRs_eq P0 h c cr rs grow : (1400 <= 2 * LpN (2 * P0 + 2))%N -> TrG (2 * P0 + 2) h c cr rs ->
  nextRs (KR (2 * P0 + 2)) cr rs grow =
  if grow then rzNext P0 cr rs ++ [reOf cr (last rs 0)] else rzNext P0 cr rs.
Proof.
  intros HL (_ & Hr & _). assert (HP : (1 <= 2 * P0 + 2)%nat) by lia.
  unfold nextRs, rzNext. rewrite (gz_gapsOf _ rs HP HL Hr). reflexivity.
Qed.
End lin3e26_chk.

Module lin3e485_digits.
Import Individual62 lin3k_phi lin3s7_blk lin3e35_wok.
Local Open Scope N_scope.
Definition core (n:nat) := repeat pC n ++ [lin3k_phi.pA;pC;pB;lin3k_phi.pA;pC;pC;lin3k_phi.pA].
Definition lead (d:nat) :=
 match d with
 | 0%nat => [pC;pB;pD;pD;pB]
 | 1%nat => [pD;pC;pB;pD;pD;lin3k_phi.pA]
 | 2%nat => [pB;pD;pC;pB;pD;pC;lin3k_phi.pA]
 | 3%nat => [pD;pB;pD;pC;pB;pC;pC;lin3k_phi.pA]
 | 4%nat => [pD;pD;pB;pD;pC;lin3k_phi.pA;pC;pC;lin3k_phi.pA]
 | 5%nat => [pD;pD;pD;pB;pD;pB;lin3k_phi.pA;pC;pC;lin3k_phi.pA]
 | 6%nat => [pD;pD;pD;pD;pB;pC;pB;lin3k_phi.pA;pC;pC;lin3k_phi.pA]
 | S (S (S (S (S (S (S n)))))) => repeat pD 5 ++ core n
 end.
Definition prefix_word d m t := lead d ++ altT t m.
Lemma core_length n : length (core n)=(n+7)%nat.
Proof. unfold core. rewrite length_app,repeat_length. reflexivity. Qed.
Lemma lead_length d : length (lead d)=(d+5)%nat.
Proof.
 do 7 (destruct d as [|d];[reflexivity|]). cbn [lead].
 rewrite length_app,repeat_length,core_length. lia.
Qed.
Lemma core_value n : 15*Tv (core n)=514660+20*4^N.of_nat (7+n).
Proof.
 induction n as [|n IH];[reflexivity|].
 change (15*(1*4^N.of_nat (S (length (core n)))+Tv (core n))=514660+20*4^N.of_nat (7+S n)).
 rewrite core_length. replace (S (n+7)) with (7+S n)%nat by lia.
 replace (7+S n)%nat with (S (7+n)) by lia.
 rewrite Nat2N.inj_succ,N.pow_succ_r'. lia.
Qed.
Definition extra d := match d with O => 120 | S O => 30 | _ => 0 end.
Lemma lead_value d :
 15*Tv (lead d)+extra d*4^N.of_nat (S (length (lead d)))=514660+20*4^N.of_nat d.
Proof.
 do 7 (destruct d as [|d];[reflexivity|]).
 cbn [lead repeat app extra N.mul_0_l].
 change (15*Tv (core d)+0=514660+20*4^N.of_nat (7+d)).
 rewrite core_value. lia.
Qed.
Lemma lead_nf d : NF (lead d).
Proof.
 do 7 (destruct d as [|d];[repeat constructor|]).
 cbn [lead repeat app]. do 5 (constructor;[reflexivity|]).
 induction d as [|d IH];[repeat constructor|].
 change (NF (pC::core d)). constructor;[reflexivity|exact IH].
Qed.
End lin3e485_digits.
