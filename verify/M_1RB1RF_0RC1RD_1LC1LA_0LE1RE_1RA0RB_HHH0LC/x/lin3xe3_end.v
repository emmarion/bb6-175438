(* lin3xe3_end: the overrun lean at any window depth.  Twin of lin3xd2_end.late_chain (contact level K-1, depth 1), with the contact level K2 and
   the depth j2 variable (K = K2 + j2) and the climber's class clK variable (as in lin3e108_tow.lean_chainG). *)
From L3 Require lin3d16_comp lin3e24_coord_p1 lin3d25_window lin3s6_kd.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d27_death lin3e9_unit lin3e9_inv lin3e12_place lin3e12_ret lin3e24_end lin3e24_law.
From Coq Require Import Znumtheory List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e108_end lin3e15_ucls lin3e15_cross.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma late2_chain clK K2 j2 H Hw g t Rt (d : Z) : let K := (K2 + j2)%nat in
  uOK clK = true -> URun clK -> (ue clK <= 4096)%N -> (1 <= K2)%nat ->
  LandG clK K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  let df := 4 * d + 12 - Z.of_N H in
  Kd K2 + lin3d16_comp.Tthr K2 <= df -> df <= UKg K2 -> Z.even (Kd K2 - df) = true ->
  Z.of_N g = Z.of_N Hw - 4 * df + 12 -> Z.of_N t = 3 * d + 14 ->
  forall j Bs G, Z.of_N G = UKg (S (K + j)) - d ->
  End24 Bs (K + j) (freshN (S (K + j))) 2 G (trailR [H] (trailR [Hw] (den Rt 0inf)))
        (N.of_nat (3 + Z.to_nat (3 * df - 13)) :: frB K2 j2 ++ t :: frB K (S j) ++ Bs)
        (N.of_nat (6 * Lp K2 + 2)) (trRuns (dtr K2) (endRuns g Rt)).
Proof.
  intros K Hok Hrun He HK2 HL Hd HH df Hlo Hhi Hev Hg Ht. assert (HK : (1 <= K)%nat) by (unfold K; lia).
  induction j as [|j IH]; intros Bs G HG.
  - rewrite Nat.add_0_r in *.
    destruct (fresh_gap K G d HK HG ltac:(lia)) as [Hb Er].
    set (s := freshN (S K)) in *. set (r := (G - bOf (S K) s)%N) in *.
    assert (Er' : r = Z.to_N (UKg K - d)) by lia.
    rewrite <- Er' in HL. destruct HL as (u & hb & HL).
    pose proof (fun l0 rr => eG_unit_w clK Hok Hrun K HK s 2 G H l0 rr u hb (fresh_le (S K)) Hb HL HH) as U. cbv zeta in U. fold r in U.
    destruct (U 0inf 0inf) as (Hs' & _ & EU & ER & _).
    set (s' := exSG clK K u hb) in *. set (n' := exNG clK K u hb) in *.
    pose proof (KR_UKg K HK) as EKR. pose proof (KR_KU K HK) as EKU.
    pose proof (UKg_le K2 HK2 j2) as Hmono. fold K in Hmono.
    apply (E_cross Bs K s 2 G [H] [(6 + 3 * s + 2)%N] s' n' (H - ue clK)%N).
    + split; [constructor; [lia|constructor]|]. split; [exact Hs'|]. intros l0 rr.
      destruct (U l0 rr) as (_ & _ & _ & _ & Run). cbn [trailR btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + 2)) with (6 + 3 * N.to_nat s + N.to_nat 2)%nat by lia. exact Run.
    + cbn [app]. unfold s. rewrite fresh_block. change (frB K 1) with [N.of_nat (6 * Lp (K + 1) + 2)]. cbn [app].
      replace (K + 1)%nat with (S K) by lia.
      replace t with (6 + 3 * s' + n')%N by lia.
      assert (Hb' : (bOf (S K) s' <= H - ue clK)%N) by (unfold UKg in *; lia).
      pose proof (lin3e24_coord_p1.e24_band2_window K2 j2 (N.of_nat (6 * Lp (S K) + 2) :: Bs) s' n' (H - ue clK)%N Hw g Rt HK2 Hs' Hb') as X.
      cbv zeta in X. fold K in X.
      assert (Ed : Uout K + Kd K - Z.of_N (H - ue clK - bOf (S K) s') = df) by (unfold df; unfold UKg in *; lia).
      rewrite Ed in X.
      refine (X Hlo _ Hev Hg).
      intros i Hi. pose proof (UKg_le K2 HK2 i) as Hm. unfold UKg in Hm, Hhi. lia.
  - pose proof (UKg_le K HK (S j)) as Hmono. replace (K + S j)%nat with (S (K + j)) in * by lia.
    destruct (fresh_gap (S (K + j)) G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    specialize (IH ((6 + 3 * freshN (S (S (K + j))) + 2)%N :: Bs) (G - bOf (S (S (K + j))) (freshN (S (S (K + j)))))%N Er).
    rewrite frB_S, <- app_assoc. cbn [app].
    replace (K + S (S j))%nat with (S (S (K + j))) by lia. rewrite <- (fresh_block (S (S (K + j)))).
    apply (E_desc Bs (S (K + j)) (freshN (S (S (K + j)))) 2 G); [lia|apply fresh_le|exact Hb|].
    replace (S (K + j) - 1)%nat with (K + j)%nat by lia. exact IH.
Qed.
Theorem late2_end clK K2 j2 j Bs s n G H Hw g t Rt : let K := (K2 + j2)%nat in
  uOK clK = true -> URun clK -> (ue clK <= 4096)%N -> (1 <= K2)%nat ->
  (s <= 2 * LpN (S (K + S j)))%N -> (bOf (S (K + S j)) s <= G)%N ->
  let d := UKg (K + S j) - Z.of_N (G - bOf (S (K + S j)) s) in
  let df := 4 * d + 12 - Z.of_N H in
  LandG clK K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  Kd K2 + lin3d16_comp.Tthr K2 <= df -> df <= UKg K2 -> Z.even (Kd K2 - df) = true ->
  Z.of_N g = Z.of_N Hw - 4 * df + 12 -> Z.of_N t = 3 * d + 14 ->
  End24 Bs (K + S j) s n G (trailR [H] (trailR [Hw] (den Rt 0inf)))
        (N.of_nat (3 + Z.to_nat (3 * df - 13)) :: frB K2 j2 ++ t :: frB K (S j) ++ (6 + 3 * s + n)%N :: Bs)
        (N.of_nat (6 * Lp K2 + 2)) (trRuns (dtr K2) (endRuns g Rt)).
Proof.
  intros K Hok Hrun He HK2 Hs Hb d df HL Hd HH Hlo Hhi Hev Hg Ht.
  apply (E_desc Bs (K + S j) s n G); [unfold K; lia|exact Hs|exact Hb|].
  replace (K + S j - 1)%nat with (K + j)%nat by lia.
  replace (K + S j)%nat with (S (K + j)) by lia.
  assert (HG : Z.of_N (G - bOf (S (S (K + j))) s) = UKg (S (K + j)) - d).
  { unfold d. replace (K + S j)%nat with (S (K + j)) by lia. lia. }
  exact (late2_chain clK K2 j2 H Hw g t Rt d Hok Hrun He HK2 HL Hd HH Hlo Hhi Hev Hg Ht j _ _ HG).
Qed.
