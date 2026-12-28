(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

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

Module lin3e32_scal.
Import lin3e9_unit lin3e9_inv lin3e11_inv lin3e8_arith lin3e18_geo lin3e18_inv lin3e26_step lin3e26_chk.
Local Open Scope Z_scope.
Lemma reOf_val cr rl : reOf cr rl = 1021 * rl + 4 * cr.
Proof.
  unfold reOf, vv. replace (1021 * (255 * rl + cr) - cr) with ((1021 * rl + 4 * cr) * 255) by ring.
  apply Z.div_mul. lia.
Qed.
Theorem re_class_range P h c cr rz : (1 <= P)%nat -> TrG P h c cr rz -> rz <> [] ->
  (cr + 255 * c) mod mZ h = 0 ->
  1021 * vv cr (last rz 0) <= 255 * (AP P + 1) + cr ->
  reOf cr (last rz 0) mod mZ h = c /\ RangeZ P (reOf cr (last rz 0)).
Proof.
  intros HP (Hres0 & Hrng0 & _ & Hnn0) Hne Hres Hcap.
  destruct (exists_last Hne) as (l0 & x & El). rewrite El, last_last in *.
  apply Forall_app in Hres0 as [_ A0], Hrng0 as [_ A1], Hnn0 as [_ A2].
  apply Forall_inv in A0, A1, A2. destruct A1 as [A1 _].
  rewrite reOf_val. pose proof (mZ_pos h) as Hm. split.
  - pose proof (Z.div_mod x (mZ h) ltac:(lia)) as D1. rewrite A0 in D1.
    pose proof (Z.div_mod (cr + 255 * c) (mZ h) ltac:(lia)) as D2. rewrite Hres, Z.add_0_r in D2.
    pose proof (Z.mod_pos_bound x (mZ h) Hm) as Hc. rewrite A0 in Hc.
    set (t := x / mZ h) in *. set (u := (cr + 255 * c) / mZ h) in *.
    replace (1021 * x + 4 * cr) with (c + (1021 * t + 4 * u) * mZ h) by (clear - D1 D2; lia).
    rewrite Z.mod_add by lia. apply Z.mod_small. exact Hc.
  - apply RangeZ_of; [exact HP| |]; unfold vv in *; lia.
Qed.
Section Mono.
Variables (h:nat) (c cr K:Z).
Hypothesis Hres : (cr + 255 * c) mod mZ h = 0.
Let f (r : Z) : Z := 256 * r + cr.
Lemma removelast_cons {A} (a : A) l : l <> [] -> removelast (a :: l) = a :: removelast l.
Proof. destruct l; [congruence|reflexivity]. Qed.
Lemma trR_map : forall rs r, Geo cr (r :: rs) ->
  removelast (trR K (f r) (map (gOut K) (r :: rs))) = map f (r :: rs).
Proof.
  induction rs as [|r2 rs IH]; intros r HG.
  - reflexivity.
  - destruct HG as [E HG]. change (map (gOut K) (r :: r2 :: rs)) with (gOut K r :: map (gOut K) (r2 :: rs)).
    cbn [trR].
    assert (E2 : gOut K r + 4 * f r - K = f r2) by (unfold gOut, f, vv in *; lia).
    rewrite E2, removelast_cons.
    + rewrite (IH r2 HG). reflexivity.
    + intro E0. pose proof (trR_length K (map (gOut K) (r2 :: rs)) (f r2)) as HL. rewrite E0 in HL. discriminate.
Qed.
Lemma nextRs_map rz b : Geo cr rz -> rz <> [] ->
  nextRs K cr rz b = map f rz ++ (if b then [reOf cr (last rz 0)] else []).
Proof.
  intros HG Hne. unfold nextRs. destruct rz as [|r rs]; [congruence|]. cbn [hd]. cbv zeta.
  change (256 * r + cr) with (f r). rewrite (trR_map rs r HG). destruct b; [reflexivity|rewrite app_nil_r; reflexivity].
Qed.
Lemma class_re r : r mod mZ h = c -> reOf cr r mod mZ h = c.
Proof.
  intro A0. pose proof (mZ_pos h) as Hm. rewrite reOf_val.
  pose proof (Z.div_mod r (mZ h) ltac:(lia)) as D1. rewrite A0 in D1.
  pose proof (Z.div_mod (cr + 255 * c) (mZ h) ltac:(lia)) as D2. rewrite Hres, Z.add_0_r in D2.
  pose proof (Z.mod_pos_bound r (mZ h) Hm) as Hc. rewrite A0 in Hc.
  set (t := r / mZ h) in *. set (u := (cr + 255 * c) / mZ h) in *.
  replace (1021 * r + 4 * cr) with (c + (1021 * t + 4 * u) * mZ h) by (clear - D1 D2; lia).
  rewrite Z.mod_add by lia. apply Z.mod_small. exact Hc.
Qed.
End Mono.
End lin3e32_scal.

Module lin3e33_lean.
Import lin3e26_step lin3e32_scal.
Section YzF.
Variables cr K UKv Av OGt PEt PE8 : Z.
Local Open Scope Z_scope.
Definition YzF (u : Z) : Z :=
  Av * reOf cr (reOf cr (256 * u + cr)) + PEt
  - ((Av + 1) * reOf cr u + OGt - 4 - K + 4 * reOf cr (256 * u + cr) - UKv - 4) + PE8.
Lemma YzF_aff u : YzF u = YzF 0 + (YzF 1 - YzF 0) * u.
Proof. unfold YzF. rewrite !reOf_val. ring. Qed.
Lemma YzF_mono u u' : 0 <= YzF 1 - YzF 0 -> u <= u' -> YzF u <= YzF u'.
Proof.
  intros Ha Hu. rewrite (YzF_aff u), (YzF_aff u'). set (a := YzF 1 - YzF 0) in *. clearbody a.
  assert (a * u <= a * u') by (apply Z.mul_le_mono_nonneg_l; assumption). lia.
Qed.
End YzF.
Section Cyc.
Variable (cr:Z).
Local Open Scope Z_scope.
Definition T4 (r : Z) : Z := 256 * reOf cr (256 * reOf cr r + cr) + cr.
End Cyc.
End lin3e33_lean.

Module lin3e36_yz.
Import Individual62 lin3e26_step lin3e32_scal lin3e33_lean.
Local Open Scope Z_scope.
Lemma YzF_slope cr K UKv Av OGt PEt PE8 :
  YzF cr K UKv Av OGt PEt PE8 1 - YzF cr K UKv Av OGt PEt PE8 0 = 1021 * (261375 * Av - 1025).
Proof. unfold YzF. rewrite !reOf_val. ring. Qed.
Theorem aY_gen cr K UKv Av OGt PEt PE8 : 1 <= Av -> 0 <= YzF cr K UKv Av OGt PEt PE8 1 - YzF cr K UKv Av OGt PEt PE8 0.
Proof. intro H. rewrite YzF_slope. lia. Qed.
Theorem YzF_fix cr K UKv Av OGt PEt PE8 m c : 0 < m -> (cr + 255 * c) mod m = 0 -> Av mod m = 0 ->
  YzF cr K UKv Av OGt PEt PE8 c mod m = (PEt + PE8 - OGt + K + UKv + 8 - 5 * c) mod m.
Proof.
  intros Hm Ht HA.
  pose proof (Z.div_mod (cr + 255 * c) m ltac:(lia)) as Dt. rewrite Ht, Z.add_0_r in Dt.
  pose proof (Z.div_mod Av m ltac:(lia)) as DA. rewrite HA, Z.add_0_r in DA.
  set (t := (cr + 255 * c) / m) in *. set (a := Av / m) in *.
  assert (E : YzF cr K UKv Av OGt PEt PE8 c =
              PEt + PE8 - OGt + K + UKv + 8 - 5 * c
              + (a * (reOf cr (reOf cr (256 * c + cr)) - reOf cr c) - 4104 * t) * m).
  { unfold YzF. rewrite !reOf_val.
    replace ((a * (1021 * (1021 * (256 * c + cr) + 4 * cr) + 4 * cr - (1021 * c + 4 * cr)) - 4104 * t) * m)
      with ((m * a) * (1021 * (1021 * (256 * c + cr) + 4 * cr) + 4 * cr - (1021 * c + 4 * cr)) - 4104 * (m * t)) by ring.
    rewrite <- DA, <- Dt. ring. }
  rewrite E. apply Z_mod_plus_full.
Qed.
Lemma Av_pos P : 1 <= 128 * 4 ^ Z.of_nat P.
Proof. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)). lia. Qed.
End lin3e36_yz.

Module lin3e34_link.
Import lin3e26_step lin3e33_lean.
Local Open Scope Z_scope.
Section Link.
Variable cr : Z.
Definition rbF (u : Z) : Z := reOf cr (reOf cr u).
Definition rcF (u : Z) : Z := reOf cr (256 * reOf cr u + cr).
Definition rdF (u : Z) : Z := reOf cr (rcF u).
Definition tauF : Z := T4 cr 0.
End Link.
End lin3e34_link.
