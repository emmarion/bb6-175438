From L3 Require lin3d16_comp lin3d44_partial_p1 lin3e24_law_p1.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d27_death lin3e9_unit lin3e9_inv lin3e12_place lin3e12_ret lin3e24_end lin3e24_law lin3d18_frame.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e24_coord.
Local Open Scope Z_scope.
Theorem deficit_r P s G : (1 <= P)%nat -> (s <= 2 * LpN (S P))%N -> (bOf (S P) s <= G)%N ->
  Kd (S P) - (Z.of_N G - UO (S P) t1 (N.to_nat s)) = Uout P + Kd P - Z.of_N (G - bOf (S P) s).
Proof.
  intros HP Hs Hb. rewrite (Kd_S P HP). pose proof (bOf_UO P s HP Hs). lia.
Qed.
Theorem e24_band2_r K j Bs s n G H g Rt : (1 <= K)%nat ->
  (s <= 2 * LpN (S (K + j)))%N -> (bOf (S (K + j)) s <= G)%N ->
  let r := Z.of_N (G - bOf (S (K + j)) s) in
  let d := Uout (K + j) + Kd (K + j) - r in
  lin3d44_partial_p1.DescOK K (S j) (Kd (S (K + j)) - d) ->
  Kd K - d <= - lin3d16_comp.Tthr K -> Z.even (Kd K - d) = true ->
  Z.of_N g = Z.of_N H - 4 * d + 12 ->
  End24 Bs (K + j) s n G (trailR [H] (den Rt 0inf))
        (N.of_nat (3 + Z.to_nat (3 * d - 13)) :: frB K j ++ (6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp K + 2))
        (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intros HK Hs Hb r d HOK Hc Hev Hg.
  pose proof (deficit_r (K + j) s G ltac:(lia) Hs Hb) as Ed. fold r in Ed. fold d in Ed.
  set (y := Z.of_N G - UO (S (K + j)) t1 (N.to_nat s)) in *.
  replace (Kd (S (K + j)) - d) with y in HOK by lia.
  rewrite <- Ed in Hc, Hev, Hg |- *.
  exact (lin3e24_law_p1.e24_band2_even K j Bs s n y G H g Rt HK Hs ltac:(unfold y; lia) HOK Hc Hev Hg).
Qed.
Lemma descOK_window K : (1 <= K)%nat -> forall j y,
  (forall i, (i < j)%nat -> Kd (K + j) - y <= Kd (K + i) + Uout (K + i)) -> lin3d44_partial_p1.DescOK K j y.
Proof.
  intro HK. induction j as [|j IH]; intros y Hw; [exact I|].
  pose proof (Kd_S (K + j) ltac:(lia)) as EK. replace (S (K + j)) with (K + S j)%nat in EK by lia.
  split.
  - specialize (Hw j ltac:(lia)). lia.
  - apply IH. intros i Hi. specialize (Hw i ltac:(lia)). lia.
Qed.
Theorem e24_band2_window K j Bs s n G H g Rt : (1 <= K)%nat ->
  (s <= 2 * LpN (S (K + j)))%N -> (bOf (S (K + j)) s <= G)%N ->
  let d := Uout (K + j) + Kd (K + j) - Z.of_N (G - bOf (S (K + j)) s) in
  Kd K + lin3d16_comp.Tthr K <= d -> (forall i, (i <= j)%nat -> d <= Kd (K + i) + Uout (K + i)) ->
  Z.even (Kd K - d) = true -> Z.of_N g = Z.of_N H - 4 * d + 12 ->
  End24 Bs (K + j) s n G (trailR [H] (den Rt 0inf))
        (N.of_nat (3 + Z.to_nat (3 * d - 13)) :: frB K j ++ (6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp K + 2))
        (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intros HK Hs Hb d Hlo Hhi Hev Hg.
  apply (e24_band2_r K j Bs s n G H g Rt HK Hs Hb); try assumption; [|fold d; lia].
  fold d. apply (descOK_window K HK). intros i Hi.
  replace (K + S j)%nat with (S (K + j)) by lia. specialize (Hhi i ltac:(lia)). lia.
Qed.
