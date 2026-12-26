(* lin3xe3_tow: LEAN2.  Twin of lin3e108_tow.ascW_lean with the lean contact's room overrun: the marker behind the contact (gap Hw) is
   absorbed, one extra marker of gap 3*df-12 (df = 4*d+12-H) stands at window depth j2 of the lean unit's train. *)
From L3 Require lin3e0_fastphi lin3s6_kd lin3d16_comp.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3d25_window lin3s7_blk.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e12_place lin3e8_arith lin3e20_asc lin3e20_zone.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e30_lv2 lin3b2_rle lin3e12_ret lin3e24_end lin3e24_law lin3e24_coord lin3e108_end lin3e108_l1 lin3e15_ucls lin3e15_cross lin3e40_cross lin3e103_asc lin3e108_tow lin3xe3_end.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lean2Gs (K jj K2 j2 : nat) (t e : N) : list N :=
  map (fun b => (b - 2)%N) (rev (frB K jj)) ++ (t - 2)%N :: map (fun b => (b - 2)%N) (rev (frB K2 j2)) ++ [(e - 2)%N; N.of_nat (6 * Lp K2)].
Definition lean2Runs (K jj K2 j2 : nat) (t e g : N) (R1 : list run) : list run :=
  trailRuns (lean2Gs K jj K2 j2 t e) (trRuns (dtr K2) (endRuns g R1)).
Theorem ascW_lean2 cl clK P K2 j2 jj X r G Gs1 H Gs2 oa ob z Rt Hw R2 : let K := (K2 + j2)%nat in
  uOK cl = true -> URun cl -> (ue cl <= 4096)%N -> uOK clK = true -> URun clK -> (ue clK <= 4096)%N ->
  (1 <= K2)%nat -> P = (K + S jj)%nat -> CrossG [cl] P r Gs1 ->
  den (trailRuns Gs2 (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))) 0inf = trailR [Hw] (den R2 0inf) ->
  let re := rAt (KR P) r (map gz Gs1) in
  let d := UKg P - re in
  let df := 4 * d + 12 - Z.of_N H in
  0 <= re -> LandG clK K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N -> 0 <= 3 * d + 14 ->
  Kd K2 + lin3d16_comp.Tthr K2 <= df -> df <= UKg K2 -> Z.even (Kd K2 - df) = true -> 0 <= Z.of_N Hw - 4 * df + 12 ->
  AscW P X r G ((Gs1 ++ H :: Gs2, oa, ob) :: z) Rt (Z.to_N X)
       [(map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs1))) ++ [(6 * lin3e0_fastphi.LpF P)%N], None, None)]
       (lean2Runs K jj K2 j2 (Z.to_N (3 * d + 14)) (N.of_nat (3 + Z.to_nat (3 * df - 13))) (Z.to_N (Z.of_N Hw - 4 * df + 12)) R2).
Proof.
  intros K Hok Hrun He HokK HrunK HeK HK2 EP HCZ ERt re d df Hre HL Hd HH Ht Hlo Hhi Hev Hg s n Hs EX EG l0 _.
  assert (HK : (1 <= K)%nat) by (unfold K; lia).
  assert (HP : (1 <= P)%nat) by lia.
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  destruct (crossU_run cl P Hok Hrun He HP Gs1 s n G Hs HCZ) as (Bs & s1 & n1 & HX & ERe & EBl).
  pose proof HX as (HB & Hs1 & RunX). set (Ge := geOf cl G Gs1) in *.
  rewrite Er in ERe, EBl. fold re in ERe.
  set (Rt2 := trailRuns Gs2 (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))).
  set (g := Z.to_N (Z.of_N Hw - 4 * df + 12)). set (t := Z.to_N (3 * d + 14)). set (e := N.of_nat (3 + Z.to_nat (3 * df - 13))).
  assert (Hb : (bOf (S P) s1 <= Ge)%N) by (clear - ERe Hre; lia).
  assert (Ed : UKg P - Z.of_N (Ge - bOf (S P) s1) = d) by (unfold d; clear - ERe Hre; lia).
  pose proof (late2_end clK K2 j2 jj Bs s1 n1 Ge H Hw g t R2) as HE. cbv zeta in HE. fold K in HE.
  specialize (HE HokK HrunK HeK HK2). rewrite <- EP in HE. rewrite Ed in HE. fold df in HE. fold e in HE.
  specialize (HE Hs1 Hb HL Hd HH Hlo Hhi Hev ltac:(unfold g; rewrite Z2N.id by exact Hg; reflexivity) ltac:(unfold t; rewrite Z2N.id by exact Ht; reflexivity)).
  destruct (end24_run l0 _ _ _ _ _ _ _ _ _ HE HB) as (Run & HB' & Ha).
  exists (e :: frB K2 j2 ++ t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs), (N.of_nat (6 * Lp K2 + 2)), (trRuns (dtr K2) (endRuns g R2)).
  split; [|split; [exact HB'|split; [exact Ha|]]].
  - eapply evstep_progress_trans; [|exact Run].
    unfold Arr, denZ. cbn [runsZ btoks flat_map]. fold Rt2.
    change (trailRuns (Gs1 ++ H :: Gs2) (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))) with (trailRuns (Gs1 ++ H :: Gs2) (runsA P oa (runsB P ob (runsZ (Pnx P) z Rt)))).
    rewrite trailRuns_den, trailR_app. cbn [trailR]. rewrite <- trailRuns_den. fold Rt2. fold Rt2 in ERt. rewrite ERt.
    exact (RunX l0 _).
  - rewrite gapsR_new, newGs_gen. cbn [fst snd].
    unfold denZ. cbn [runsZ runsA runsB]. rewrite !trailRuns_den.
    assert (EL : last (e :: frB K2 j2 ++ t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) (N.of_nat (6 * Lp K2 + 2)) = Z.to_N X /\
                 tl (map (fun b => (b - 2)%N) (rev (N.of_nat (6 * Lp K2 + 2) :: e :: frB K2 j2 ++ t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs))) =
                 (map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (map gz Gs1))) ++ [(6 * lin3e0_fastphi.LpF P)%N]) ++ lean2Gs K jj K2 j2 t e).
    { rewrite EX in EBl.
      destruct (newGs_vals Bs (6 + 3 * s1 + n1)%N _ _ EBl) as [F1 F2]. rewrite newGs_gen in F1, F2. cbn [fst snd] in F1, F2.
      split.
      - replace (e :: frB K2 j2 ++ t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs) with ((e :: frB K2 j2 ++ t :: frB K (S jj)) ++ (6 + 3 * s1 + n1)%N :: Bs)
          by (cbn [app]; rewrite <- app_assoc; reflexivity).
        rewrite last_app108 by discriminate. rewrite last_cons108, <- F1, N2Z.id. reflexivity.
      - replace (N.of_nat (6 * Lp K2 + 2) :: e :: frB K2 j2 ++ t :: frB K (S jj) ++ (6 + 3 * s1 + n1)%N :: Bs)
          with (([N.of_nat (6 * Lp K2 + 2); e] ++ frB K2 j2 ++ [t] ++ frB K (S jj)) ++ (6 + 3 * s1 + n1)%N :: Bs)
          by (cbn [app]; rewrite <- !app_assoc; reflexivity).
        rewrite rev_app_distr, map_app.
        assert (Hne : map (fun b : N => (b - 2)%N) (rev ((6 + 3 * s1 + n1)%N :: Bs)) <> []).
        { intro E. apply (f_equal (@length N)) in E. rewrite length_map, length_rev in E. discriminate E. }
        rewrite tl_app108 by exact Hne. rewrite F2. rewrite map_map. rewrite <- app_assoc. f_equal; [apply map_ext; intro x; f_equal; lia|].
        unfold lean2Gs. rewrite frB_S. rewrite !rev_app_distr, !map_app. cbn [rev app map]. rewrite <- !app_assoc. cbn [app].
        f_equal; [rewrite <- EP, lin3e0_fastphi.LpF_eq, LpN_eq; lia|]. f_equal. f_equal. f_equal. f_equal. f_equal. lia. }
    destruct EL as [E1 E2]. rewrite E1, E2. unfold lean2Runs. rewrite trailR_app, trailRuns_den. reflexivity.
Qed.
