From BusyCoq Require BB62 Helper.
From L3 Require lin3e0_fastphi lin3e772_res lin3x10_even.
From Coq Require Import Lia List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e8_arith.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e30_lv2 lin3e17_ret lin3e24_law lin3e15_ucls lin3e40_cross lin3e103_asc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_train lin3d28_dd lin3r13_psi lin3r20_jumpc lin3e9_unit lin3e15_psi lin3e15_cross lin3e17_val lin3e17_law lin3e16_turn lin3e17_bval lin3e17_valb lin3e27_merge lin3e28_merge lin3e108_tow lin3e108_end lin3e108_l1 lin3m2_ahalf lin3e20_zone lin3e20_asc lin3e24_end lin3e9_inv.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma merge_even K s n z (hb := (LpN (S K) <? s)%N) :
  (1 <= K)%nat -> (s <= 2 * LpN (S K))%N -> (2 <= LpN K)%N ->
  Z.of_N (bOf (S K) s) = KR K - 4 * z -> 3 * Z.of_N s + Z.of_N n = KU K - 3 * z - 6 ->
  forall PE rhoE nE, mergeB (S K) s n (6 * LpN K - 4)%N (dtsN K) = Some (PE, rhoE, nE) ->
  PE = PEof K /\
  3 * Z.of_N rhoE + Z.of_N nE + 3 = (128 * 4 ^ Z.of_nat K + 1) * z + OGc (S K) (KR K) hb + (KU K - KR K) - 6 /\
  psi (FE PE tE) rhoE = 128 * 4 ^ Z.of_nat K * z + PEc (S K) (KR K) hb.
Proof.
  intros HK Hs HL Hb Hsn PE rhoE nE EM.
  assert (E0 : (S K - 1)%nat = K) by lia.
  assert (EM' : mergeB (S K) s n (6 * LpN (S K - 1) - 4)%N (dtsN (S K - 1)) = Some (PE, rhoE, nE)) by (rewrite E0; exact EM).
  destruct (mergeB_val (S K) s n PE rhoE nE EM') as (EP & _ & Hq & E1 & E2 & E3 & E4). cbv zeta in E1, E2, E3, E4.
  fold hb in E1, E2, E3, E4. rewrite E0 in E1, E2.
  pose proof (bOf_psi (S K) s Hs) as EB. rewrite Hb in EB.
  set (rho := (if hb then (s - LpN (S K) - 1)%N else (s - 1)%N)) in *.
  set (E := Ev (blkN (S K) rho)) in *.
  assert (EE : E = KR K - 4 * z + Cw (S K) hb) by (unfold Cw; lia).
  split; [unfold PEof; lia|]. unfold OGc, PEc. rewrite E0. subst PE.
  set (p4 := 4 ^ Z.of_nat K) in *. set (p2 := 4 ^ Z.of_nat (2 * S K - 3)) in *.
  set (cw := Cw (S K) hb) in *. set (cb := CB (S K) (hdd hb)) in *. set (ck := lin3e17_law.cK K) in *.
  set (off := Z.of_N (offR (FO (S K) t1) (regN hb))) in *.
  rewrite EE in E1, E2. clear - E1 E2 E4 Hsn. split; nia.
Qed.
Theorem merge_even_ex ent K k0 jw s n z :
  let hb := (LpN (S K) <? s)%N in
  let rho := if hb then (s - LpN (S K) - 1)%N else (s - 1)%N in
  let D := lin3e772_res.offset K hb (KR K) z in
  (1 <= rho < LpN (S K))%N -> (2 <= LpN K)%N ->
  Z.of_N (bOf (S K) s) = KR K - 4 * z ->
  4 - 8 * 4 ^ Z.of_nat K < D -> 15 * D <= 112 * 4 ^ Z.of_nat K ->
  mwin ent K k0 jw (Z.to_N (D mod 4 ^ Z.of_nat (S (S jw)))) = true ->
  exists PE rhoE nE, mergeB (S K) s n (6 * LpN K - 4)%N (dtsN K) = Some (PE, rhoE, nE).
Proof.
  intros hb rho D Hr HL Hb Lo Hi W.
  assert (HG : (6 <= 6 * LpN K - 4)%N) by lia.
  refine (lin3e772_res.signed_win ent K k0 jw s n (6 * LpN K - 4)%N D Hr HG _ Lo Hi W).
  exact (lin3e772_res.hit_offset K s (6 * LpN K - 4)%N (KR K) z Hr HG ltac:(rewrite Hb; lia)).
Qed.
Section Contact.
Variables (clK : ucl) (K : nat).
Hypothesis Hok : uOK clK = true.
Hypothesis Hrun : URun clK.
Hypothesis He : (ue clK <= 4096)%N.
Hypothesis HK : (2 <= K)%nat.
Hypothesis HL : (4096 <= 6 * LpN K)%N.
Variables (d : Z) (H g : N) (Rt : list run).
Local Notation y := (UKg K - d).
Local Notation z0 := (Z.of_N H - 4 - KR K + 4 * y).
Hypothesis Land1 : LandG clK K (Z.to_N y).
Hypothesis Hy : 0 <= y.
Hypothesis HH : (4096 <= H)%N.
Hypothesis Hz : 0 <= z0.
Variables (s3 n3 rhoE nE : N).
Hypothesis Out2 : lin3x10_even.EvenOut K (Z.to_N z0) s3 n3.
Hypothesis EM : mergeB (S K) s3 n3 (6 * LpN K - 4)%N (dtsN K) = Some (PEof K, rhoE, nE).
Hypothesis Hg : (4100 <= g)%N.
Hypothesis Room : (usedFN (FE (PEof K) tE) rhoE rhoE + N.of_nat (cOv (PEof K)) <= g - 4)%N.
Definition restE : N := (g - 4 - usedFN (FE (PEof K) tE) rhoE rhoE - N.of_nat (cOv (PEof K)))%N.
Theorem lean_merge_end Bs s n G : (s <= 2 * LpN (S (S K)))%N -> (bOf (S (S K)) s <= G)%N ->
  d = UKg (S K) - Z.of_N (G - bOf (S (S K)) s) ->
  End24 Bs (S K) s n G (trailR [H] (den (runsA (S K) (Some g) Rt) 0inf))
    (Z.to_N (3 * d + 14) :: N.of_nat (6 * Lp (S K) + 2) :: (6 + 3 * s + n)%N :: Bs) (5 + 3 * rhoE + nE)%N
    (sRuns (WOv (PEof K)) ++ (S0, restE) :: Rt).
Proof.
  intros Hs Hb Ed. assert (HK1 : (1 <= K)%nat) by lia.
  apply (E_desc Bs (S K) s n G); [lia|exact Hs|exact Hb|].
  replace (S K - 1)%nat with K by lia.
  set (G1 := (G - bOf (S (S K)) s)%N) in *.
  destruct (fresh_gap K G1 d HK1 ltac:(lia) ltac:(lia)) as [Hb1 Er].
  set (s1 := freshN (S K)) in *. set (r := (G1 - bOf (S K) s1)%N) in *.
  assert (Er' : r = Z.to_N y) by lia.
  pose proof Land1 as L1. rewrite <- Er' in L1. destruct L1 as (u & hb & L1).
  pose proof (fun l0 rr => eG_unit_w clK Hok Hrun K HK1 s1 2 G1 H l0 rr u hb (fresh_le (S K)) Hb1 L1 HH) as U. cbv zeta in U. fold r in U.
  destruct (U 0inf 0inf) as (Hs' & _ & EU & ER & _).
  set (s2 := exSG clK K u hb) in *. set (n2 := exNG clK K u hb) in *.
  pose proof (KR_UKg K HK1) as EKR. pose proof (KR_KU K HK1) as EKU.
  assert (Ez : Z.of_N (H - ue clK) - Z.of_N (bOf (S K) s2) = z0) by lia.
  assert (Hb2 : (bOf (S K) s2 <= H - ue clK)%N) by lia.
  assert (Et : (6 + 3 * s2 + n2)%N = Z.to_N (3 * d + 14)) by lia.
  assert (X3 : Crosses K s2 n2 (H - ue clK)%N [(6 * LpN K)%N] [(6 + 3 * s2 + n2)%N] s3 n3 (6 * LpN K - 4)%N).
  { apply (lin3x10_even.even_cross K s2 n2 _ _ s3 n3 HK1 Hs' Hb2); [|exact HL].
    replace (H - ue clK - bOf (S K) s2)%N with (Z.to_N z0) by lia. exact Out2. }
  rewrite (denA_some (S K) g Rt ltac:(lia)). cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq.
  change (trainR (List.map N.to_nat (@cons N (6 * LpN K)%N (dtsN K))) (Dd *> [S0]^^(N.to_nat g) *> den Rt 0inf))
    with (trailR [(6 * LpN K)%N] (trainR (List.map N.to_nat (dtsN K)) (Dd *> [S0]^^(N.to_nat g) *> den Rt 0inf))).
  apply (E_cross ((6 + 3 * s + n)%N :: Bs) K s1 2 G1 [H] [(6 + 3 * s1 + 2)%N] s2 n2 (H - ue clK)%N).
  { split; [constructor; [lia|constructor]|]. split; [exact Hs'|]. intros l0 rr.
    destruct (U l0 rr) as (_ & _ & _ & _ & Run). cbn [trailR btoks flat_map app].
    replace (N.to_nat (6 + 3 * s1 + 2)) with (6 + 3 * N.to_nat s1 + N.to_nat 2)%nat by lia. exact Run. }
  cbn [app]. unfold s1. rewrite fresh_block. rewrite <- Et.
  apply (E_cross (N.of_nat (6 * Lp (S K) + 2) :: (6 + 3 * s + n)%N :: Bs) K s2 n2 (H - ue clK)%N [(6 * LpN K)%N] [(6 + 3 * s2 + n2)%N]
           s3 n3 (6 * LpN K - 4)%N _ _ _ _ X3).
  cbn [app]. unfold restE.
  exact (E_merge _ K s3 n3 (6 * LpN K - 4)%N (dtsN K) (PEof K) rhoE nE g Rt EM Hg Room).
Qed.
End Contact.
Theorem ascW_lean_merge cl clK K X r G Gs1 H g ob z Rt s3 n3 rhoE nE :
  let P := S K in
  uOK cl = true -> URun cl -> (ue cl <= 4096)%N -> uOK clK = true -> URun clK -> (ue clK <= 4096)%N ->
  (2 <= K)%nat -> (4096 <= 6 * LpN K)%N -> CrossG [cl] P r Gs1 ->
  let re := rAt (KR P) r (List.map gz Gs1) in
  let d := UKg P - re in
  let y := UKg K - d in
  let z0 := Z.of_N H - 4 - KR K + 4 * y in
  0 <= re -> LandG clK K (Z.to_N y) -> 0 <= y -> (4096 <= H)%N -> 0 <= 3 * d + 14 ->
  0 <= z0 -> lin3x10_even.EvenOut K (Z.to_N z0) s3 n3 ->
  mergeB (S K) s3 n3 (6 * LpN K - 4)%N (dtsN K) = Some (PEof K, rhoE, nE) ->
  (4100 <= g)%N -> (usedFN (FE (PEof K) tE) rhoE rhoE + N.of_nat (cOv (PEof K)) <= g - 4)%N ->
  AscW P X r G ((Gs1 ++ [H], Some g, ob) :: z) Rt (Z.to_N X)
       [(List.map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (List.map gz Gs1))) ++ [(6 * lin3e0_fastphi.LpF P)%N], None, None)]
       (trailRuns [Z.to_N (3 * d + 12); (3 * rhoE + nE + 3)%N]
          (sRuns (WOv (PEof K)) ++ (S0, restE K g rhoE) :: runsB P ob (runsZ (Pnx P) z Rt))).
Proof.
  intros P Hok Hrun He HokK HrunK HeK HK HLK HCZ re d y z0 Hre Land1 Hy HH Ht Hz Out2 EM Hg Room s n Hs EX EG l0 _.
  assert (HP : (1 <= P)%nat) by (unfold P; lia).
  assert (Er : (Z.of_N G - Z.of_N (bOf (S P) s))%Z = r) by (clear - EG; lia).
  rewrite <- Er in HCZ.
  destruct (crossU_run cl P Hok Hrun He HP Gs1 s n G Hs HCZ) as (Bs & s1 & n1 & HX & ERe & EBl).
  pose proof HX as (HB & Hs1 & RunX). set (Ge := geOf cl G Gs1) in *.
  rewrite Er in ERe, EBl. fold re in ERe.
  set (Rt2 := runsB P ob (runsZ (Pnx P) z Rt)).
  assert (Hb : (bOf (S P) s1 <= Ge)%N) by (clear - ERe Hre; lia).
  assert (Ed : d = UKg P - Z.of_N (Ge - bOf (S P) s1)) by (unfold d; clear - ERe Hre; lia).
  pose proof (lean_merge_end clK K HokK HrunK HeK HK HLK d H g Rt2 Land1 Hy HH Hz s3 n3 rhoE nE Out2 EM Hg Room Bs s1 n1 Ge Hs1 Hb Ed) as HE.
  fold P in HE.
  destruct (end24_run l0 _ _ _ _ _ _ _ _ _ HE HB) as (Run & HB' & Ha).
  exists (Z.to_N (3 * d + 14) :: N.of_nat (6 * Lp P + 2) :: (6 + 3 * s1 + n1)%N :: Bs), (5 + 3 * rhoE + nE)%N,
    (sRuns (WOv (PEof K)) ++ (S0, restE K g rhoE) :: Rt2).
  split; [|split; [exact HB'|split; [exact Ha|]]].
  - eapply evstep_progress_trans; [|exact Run].
    unfold Arr, denZ. cbn [runsZ btoks flat_map]. fold Rt2.
    rewrite trailRuns_den, trailR_app. exact (RunX l0 _).
  - rewrite gapsR_new, newGs_gen. cbn [fst snd].
    unfold denZ. cbn [runsZ runsA runsB]. rewrite !trailRuns_den.
    assert (EL : List.last (Z.to_N (3 * d + 14) :: N.of_nat (6 * Lp P + 2) :: (6 + 3 * s1 + n1)%N :: Bs) (5 + 3 * rhoE + nE)%N = Z.to_N X /\
                 List.tl (List.map (fun b => (b - 2)%N) (rev ((5 + 3 * rhoE + nE)%N :: Z.to_N (3 * d + 14) :: N.of_nat (6 * Lp P + 2) :: (6 + 3 * s1 + n1)%N :: Bs))) =
                 (List.map (fun x => Z.to_N (KU P + 4 - 3 * x)) (removelast (trR (KR P) r (List.map gz Gs1))) ++ [(6 * lin3e0_fastphi.LpF P)%N])
                  ++ [Z.to_N (3 * d + 12); (3 * rhoE + nE + 3)%N]).
    { rewrite EX in EBl.
      destruct (newGs_vals Bs (6 + 3 * s1 + n1)%N _ _ EBl) as [F1 F2]. rewrite newGs_gen in F1, F2. cbn [fst snd] in F1, F2.
      split.
      - rewrite !last_cons108. rewrite <- F1, N2Z.id. reflexivity.
      - change ((5 + 3 * rhoE + nE)%N :: Z.to_N (3 * d + 14) :: N.of_nat (6 * Lp P + 2) :: (6 + 3 * s1 + n1)%N :: Bs)
          with ([(5 + 3 * rhoE + nE)%N; Z.to_N (3 * d + 14); N.of_nat (6 * Lp P + 2)] ++ (6 + 3 * s1 + n1)%N :: Bs).
        rewrite rev_app_distr. rewrite List.map_app.
        assert (Hne : List.map (fun b : N => (b - 2)%N) (rev ((6 + 3 * s1 + n1)%N :: Bs)) <> []).
        { intro E. apply (f_equal (@length N)) in E. rewrite length_map, length_rev in E. discriminate E. }
        rewrite tl_app108 by exact Hne. rewrite F2. rewrite List.map_map. cbn [rev app List.map]. rewrite <- !app_assoc. cbn [app].
        f_equal; [apply List.map_ext; intro x; f_equal; lia|].
        f_equal; [rewrite lin3e0_fastphi.LpF_eq, LpN_eq; lia|]. f_equal; [lia|]. f_equal. lia. }
    destruct EL as [E1 E2]. rewrite E1, E2. rewrite trailR_app. reflexivity.
Qed.
