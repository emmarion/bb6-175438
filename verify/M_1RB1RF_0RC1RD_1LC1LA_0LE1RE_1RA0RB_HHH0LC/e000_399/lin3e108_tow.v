From L3 Require lin3e0_fastphi lin3s6_kd.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3d25_window lin3s7_blk.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e12_place lin3e8_arith lin3e20_asc lin3e20_zone.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e30_lv2 lin3b2_rle lin3e12_ret lin3e24_end lin3e24_law lin3e24_coord lin3e108_end lin3e108_l1 lin3e15_ucls lin3e15_cross lin3e40_cross lin3e103_asc.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
        + pose proof (UKg_C K). lia.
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
    apply (E_desc Bs (S (K + j)) (freshN (S (S (K + j)))) 2 G); [lia|apply fresh_le|exact Hb|].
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
  apply andb_prop in H5 as [A B]. apply N.leb_le in A, B. apply andb_true_intro. split; apply N.leb_le; lia.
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
      destruct (LpN_diff K (P - K)) as [q Eq]. replace (K + (P - K))%nat with P in Eq by lia.
      assert (Ed : exists q', 4 ^ Z.of_nat (S K) = q' * mZ h).
      { exists (4 ^ Z.of_nat (K - h)). unfold mZ. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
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
