(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d20_to_d39_inst d40_to_r20_jumpc d44_to_e24_end_p1
 e12_to_e17_bval.
From L3 Require lin3d25_train_p1.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e24_law_p1.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d25_train lin3d27_death lin3m1_shed lin3e9_inv lin3e12_place lin3e12_ret
 lin3e24_end lin3d18_frame lin3e24_law.
Lemma cA_S P : cA (S P) = cA P + 3 * lin3d14_kappa.delta P.
Proof.
  pose proof (lin3d25_train_p1.stepB_y P 0 0) as E. rewrite stepm_eq, lin3d25_train_p1.muZ_S in E. unfold Kturn in E. lia.
Qed.
Definition Cdef (K : nat) : Z := 3 * Kd K + cA K - 2 ^ muZ K.
Lemma Cdef_S K : (1 <= K)%nat -> Cdef (S K) = Cdef K.
Proof. intro H. unfold Cdef. rewrite (Kd_S K H), cA_S, lin3d25_train_p1.muZ_S. unfold Kturn. lia. Qed.
Lemma Cdef_1 : Cdef 1 = 12.
Proof. unfold Cdef. rewrite (lin3d39_inst.cAN_eq 1 ltac:(lia)). vm_compute. reflexivity. Qed.
Theorem Cdef_const K : (1 <= K)%nat -> Cdef K = 12.
Proof.
  intro H. destruct K as [|K]; [lia|]. clear H. induction K as [|K IH]; [exact Cdef_1|].
  rewrite Cdef_S by lia. exact IH.
Qed.
Lemma deficit_inv K (y : Z) : (1 <= K)%nat -> Kd (S K) - y = Kd K - (y - Kturn K).
Proof. intro H. rewrite (Kd_S K H). lia. Qed.
Lemma dsc_deficit K : (1 <= K)%nat -> forall j y, Kd (K + j) - y = Kd K - lin3d44_partial_p1.dsc K j y.
Proof.
  intro HK. induction j as [|j IH]; intro y.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite lin3d44_partial_p1.dsc_S, <- IH. replace (K + S j)%nat with (S (K + j)) by lia. apply deficit_inv. lia.
Qed.
Lemma mE_deficit K e : (1 <= K)%nat -> mE K e = 3 * (Kd K - e) - 13.
Proof. intro H. pose proof (Cdef_const K H) as C. unfold Cdef in C. unfold mE. lia. Qed.
Theorem e24_contact_even Bs P (e : Z) G H g Rt :
  e <= - lin3d16_comp.Tthr (S P) -> Z.even e = true -> Z.of_N G = Uout (S P) + e ->
  Z.of_N g = Z.of_N H - 4 * (Kd (S P) - e) + 12 ->
  End24 Bs P (freshN (S P)) 2 G (trailR [H] (den Rt 0inf))
        (N.of_nat (3 + Z.to_nat (3 * (Kd (S P) - e) - 13)) :: Bs) (N.of_nat (6 * Lp (S P) + 2))
        (trRuns (dtr (S P)) (endRuns g Rt)).
Proof.
  intros Hc Hev HG Hg. set (K := S P) in *.
  assert (HK : (1 <= K)%nat) by (unfold K; lia).
  assert (Hneg : e < 0) by (unfold lin3d16_comp.Tthr, lin3d14_kappa.e in Hc; lia).
  pose proof (Kd_nonneg K) as HKd.
  pose proof (Cdef_const K HK) as C. unfold Cdef in C.
  set (h := Z.to_N (Uout K + (Z.of_N g + Kd K))).
  assert (Hh : Z.of_N h = Uout K + (Z.of_N g + Kd K)) by (unfold h; lia).
  rewrite <- (mE_deficit K e HK).
  apply (E_comp Bs P G H (N.of_nat (3 + Z.to_nat (mE K e))) h).
  - apply (lin3e24_end_p1.comp_even K e G H h HK Hc Hev HG).
    unfold Hblank, cA in *. change (lin3d18_comp.gterm 0) with 0. rewrite N_nat_Z, Hh. lia.
  - replace P with (K - 1)%nat at 1 by (unfold K; lia).
    apply (E_free _ K (Z.of_N g + Kd K) h g Rt HK Hh); lia.
Qed.
Lemma chain_even K H g Rt : (1 <= K)%nat -> forall j Bs (y : Z) G,
  Z.of_N G = Uout (K + j) + y -> lin3d44_partial_p1.DescOK K j y ->
  let e := lin3d44_partial_p1.dsc K j y in
  e <= - lin3d16_comp.Tthr K -> Z.even e = true ->
  Z.of_N g = Z.of_N H - 4 * (Kd K - e) + 12 ->
  End24 Bs (K + j - 1) (freshN (K + j)) 2 G (trailR [H] (den Rt 0inf))
        (N.of_nat (3 + Z.to_nat (3 * (Kd K - e) - 13)) :: frB K j ++ Bs) (N.of_nat (6 * Lp K + 2))
        (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intro HK. induction j as [|j IH]; intros Bs y G HG HOK e Hc Hev Hg.
  - rewrite Nat.add_0_r in *. unfold e in *. cbn [lin3d44_partial_p1.dsc] in *. destruct K as [|P]; [lia|].
    replace (S P - 1)%nat with P by lia. cbn [frB seq map app].
    exact (e24_contact_even Bs P y G H g Rt Hc Hev HG Hg).
  - destruct HOK as (Hy & HOK). unfold e in *. rewrite lin3d44_partial_p1.dsc_S in *.
    set (y1 := y - Kturn (K + j)) in *.
    set (h := Z.to_N (Uout (K + j) + y1)).
    assert (Hh : Z.of_N h = Uout (K + j) + y1) by (unfold h, y1; lia).
    specialize (IH ((6 + 3 * freshN (K + S j) + 2)%N :: Bs) y1 h Hh HOK Hc Hev Hg).
    rewrite frB_S, <- app_assoc. cbn [app]. rewrite <- fresh_block.
    replace (K + S j - 1)%nat with (K + j)%nat by lia.
    apply (E_shed Bs (K + j) (freshN (K + S j)) 2 y G h); [lia| | | |].
    + replace (S (K + j)) with (K + S j)%nat by lia. apply fresh_le.
    + unfold freshN. rewrite Nat2N.id. replace (S (K + j)) with (K + S j)%nat by lia. exact HG.
    + unfold y1 in Hh. rewrite Hh. lia.
    + replace (K + S j)%nat with (S (K + j)) in IH |- * by lia. exact IH.
Qed.
Theorem e24_band2_even K j Bs s n (y : Z) G H g Rt : (1 <= K)%nat ->
  (s <= 2 * LpN (S (K + j)))%N -> Z.of_N G = UO (S (K + j)) t1 (N.to_nat s) + y ->
  lin3d44_partial_p1.DescOK K (S j) y ->
  let d := Kd (S (K + j)) - y in
  Kd K - d <= - lin3d16_comp.Tthr K -> Z.even (Kd K - d) = true ->
  Z.of_N g = Z.of_N H - 4 * d + 12 ->
  End24 Bs (K + j) s n G (trailR [H] (den Rt 0inf))
        (N.of_nat (3 + Z.to_nat (3 * d - 13)) :: frB K j ++ (6 + 3 * s + n)%N :: Bs) (N.of_nat (6 * Lp K + 2))
        (trRuns (dtr K) (endRuns g Rt)).
Proof.
  intros HK Hs HG HOK d Hc Hev Hg.
  assert (Ed : d = Kd K - lin3d44_partial_p1.dsc K (S j) y).
  { unfold d. rewrite <- (dsc_deficit K HK (S j) y). replace (K + S j)%nat with (S (K + j)) by lia. reflexivity. }
  destruct HOK as (Hy & HOK). rewrite lin3d44_partial_p1.dsc_S in Ed.
  set (y1 := y - Kturn (K + j)) in *.
  set (h := Z.to_N (Uout (K + j) + y1)).
  assert (Hh : Z.of_N h = Uout (K + j) + y1) by (unfold h, y1; lia).
  assert (Ee : Kd K - d = lin3d44_partial_p1.dsc K j y1) by lia.
  rewrite Ee in Hc, Hev.
  pose proof (chain_even K H g Rt HK j ((6 + 3 * s + n)%N :: Bs) y1 h Hh HOK Hc Hev ltac:(lia)) as HE.
  replace (Kd K - lin3d44_partial_p1.dsc K j y1) with d in HE by lia.
  assert (HKj : (1 <= K + j)%nat) by lia.
  apply (E_shed Bs (K + j) s n y G h _ _ _ _ HKj Hs HG); [unfold y1 in Hh; rewrite Hh; lia|exact HE].
Qed.
End lin3e24_law_p1.

Module lin3e24_coord_p1.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3d25_comp lin3d27_death lin3e9_unit lin3e9_inv lin3e12_place lin3e12_ret lin3e24_end
 lin3e24_law lin3d18_frame lin3e24_coord.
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
End lin3e24_coord_p1.
