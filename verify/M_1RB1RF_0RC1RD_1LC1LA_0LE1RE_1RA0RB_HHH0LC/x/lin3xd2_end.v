From L3 Require lin3d16_comp lin3e24_coord_p1.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d27_death lin3e9_unit lin3e9_inv lin3e12_place lin3e12_ret lin3e24_end lin3e24_law.
From Coq Require Import Znumtheory List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e108_end.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma late_chain K H Hw g t Rt (d : Z) : (2 <= K)%nat ->
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  let df := 4 * d + 12 - Z.of_N H in
  Kd (K - 1) + lin3d16_comp.Tthr (K - 1) <= df -> df <= UKg (K - 1) -> Z.even (Kd (K - 1) - df) = true ->
  Z.of_N g = Z.of_N Hw - 4 * df + 12 -> Z.of_N t = 3 * d + 14 ->
  forall j Bs G, Z.of_N G = UKg (S (K + j)) - d ->
  End24 Bs (K + j) (freshN (S (K + j))) 2 G (trailR [H] (trailR [Hw] (den Rt 0inf)))
        (N.of_nat (3 + Z.to_nat (3 * df - 13)) :: N.of_nat (6 * Lp K + 2) :: t :: frB K (S j) ++ Bs)
        (N.of_nat (6 * Lp (K - 1) + 2)) (trRuns (dtr (K - 1)) (endRuns g Rt)).
Proof.
  intros HK HL Hd HH df Hlo Hhi Hev Hg Ht. induction j as [|j IH]; intros Bs G HG.
  - rewrite Nat.add_0_r in *.
    destruct (fresh_gap K G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    set (s := freshN (S K)) in *. set (r := (G - bOf (S K) s)%N) in *.
    assert (Er' : r = Z.to_N (UKg K - d)) by lia.
    rewrite <- Er' in HL.
    pose proof (fun l0 rr => e9_unit K ltac:(lia) s 2 G H l0 rr (fresh_le (S K)) Hb HL HH) as U. cbv zeta in U. fold r in U.
    destruct (U 0inf 0inf) as (Hs' & _ & EU & ER & _).
    set (s' := exS K r) in *. set (n' := exN K r) in *.
    pose proof (KR_UKg K ltac:(lia)) as EKR. pose proof (KR_KU K ltac:(lia)) as EKU.
    pose proof (UKg_le (K - 1) ltac:(lia) 1) as Hmono. replace (K - 1 + 1)%nat with K in Hmono by lia.
    apply (E_cross Bs K s 2 G [H] [(6 + 3 * s + 2)%N] s' n' (H - 4)%N).
    + split; [constructor; [lia|constructor]|]. split; [exact Hs'|]. intros l0 rr.
      destruct (U l0 rr) as (_ & _ & _ & _ & Run). cbn [trailR btoks flat_map app].
      replace (N.to_nat (6 + 3 * s + 2)) with (6 + 3 * N.to_nat s + N.to_nat 2)%nat by lia. exact Run.
    + cbn [app]. unfold s. rewrite fresh_block. change (frB K 1) with [N.of_nat (6 * Lp (K + 1) + 2)]. cbn [app].
      replace (K + 1)%nat with (S K) by lia.
      replace t with (6 + 3 * s' + n')%N by lia.
      assert (Hb' : (bOf (S (K - 1 + 1)) s' <= H - 4)%N).
      { replace (K - 1 + 1)%nat with K by lia. unfold UKg in *. lia. }
      assert (Hs2 : (s' <= 2 * LpN (S (K - 1 + 1)))%N) by (replace (K - 1 + 1)%nat with K by lia; exact Hs').
      pose proof (lin3e24_coord_p1.e24_band2_window (K - 1) 1 (N.of_nat (6 * Lp (S K) + 2) :: Bs) s' n' (H - 4)%N Hw g Rt ltac:(lia) Hs2 Hb') as X.
      cbv zeta in X.
      assert (Ed : Uout (K - 1 + 1) + Kd (K - 1 + 1) - Z.of_N (H - 4 - bOf (S (K - 1 + 1)) s') = df).
      { replace (K - 1 + 1)%nat with K by lia. unfold df. unfold UKg in *. lia. }
      rewrite Ed in X.
      specialize (X Hlo ltac:(intros i Hi; destruct i as [|[|i]]; [rewrite Nat.add_0_r; unfold UKg in Hhi; lia
                                                                 |unfold UKg in Hmono; lia|lia]) Hev Hg).
      replace (K - 1 + 1)%nat with K in X by lia.
      change (frB (K - 1) 1) with [N.of_nat (6 * Lp (K - 1 + 1) + 2)] in X.
      replace (K - 1 + 1)%nat with K in X by lia. exact X.
  - pose proof (UKg_le K ltac:(lia) (S j)) as Hmono. replace (K + S j)%nat with (S (K + j)) in *  by lia.
    destruct (fresh_gap (S (K + j)) G d ltac:(lia) HG ltac:(lia)) as [Hb Er].
    specialize (IH ((6 + 3 * freshN (S (S (K + j))) + 2)%N :: Bs) (G - bOf (S (S (K + j))) (freshN (S (S (K + j)))))%N Er).
    rewrite frB_S, <- app_assoc. cbn [app].
    replace (K + S (S j))%nat with (S (S (K + j))) by lia. rewrite <- (fresh_block (S (S (K + j)))).
    apply (E_desc Bs (S (K + j)) (freshN (S (S (K + j)))) 2 G); [lia|apply fresh_le|exact Hb|].
    replace (S (K + j) - 1)%nat with (K + j)%nat by lia. exact IH.
Qed.
Theorem late_end K j Bs s n G H Hw g t Rt : (2 <= K)%nat ->
  (s <= 2 * LpN (S (K + S j)))%N -> (bOf (S (K + S j)) s <= G)%N ->
  let d := UKg (K + S j) - Z.of_N (G - bOf (S (K + S j)) s) in
  let df := 4 * d + 12 - Z.of_N H in
  LandP K (Z.to_N (UKg K - d)) -> 0 <= UKg K - d -> (4096 <= H)%N ->
  Kd (K - 1) + lin3d16_comp.Tthr (K - 1) <= df -> df <= UKg (K - 1) -> Z.even (Kd (K - 1) - df) = true ->
  Z.of_N g = Z.of_N Hw - 4 * df + 12 -> Z.of_N t = 3 * d + 14 ->
  End24 Bs (K + S j) s n G (trailR [H] (trailR [Hw] (den Rt 0inf)))
        (N.of_nat (3 + Z.to_nat (3 * df - 13)) :: N.of_nat (6 * Lp K + 2) :: t :: frB K (S j) ++ (6 + 3 * s + n)%N :: Bs)
        (N.of_nat (6 * Lp (K - 1) + 2)) (trRuns (dtr (K - 1)) (endRuns g Rt)).
Proof.
  intros HK Hs Hb d df HL Hd HH Hlo Hhi Hev Hg Ht.
  apply (E_desc Bs (K + S j) s n G); [lia|exact Hs|exact Hb|].
  replace (K + S j - 1)%nat with (K + j)%nat by lia.
  replace (K + S j)%nat with (S (K + j)) by lia.
  apply (late_chain K H Hw g t Rt d HK HL Hd HH Hlo Hhi Hev Hg Ht j).
  unfold d. replace (K + S j)%nat with (S (K + j)) by lia. lia.
Qed.
