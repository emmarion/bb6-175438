From BusyCoq Require Import Individual62.
From L3 Require Import lin3e9_unit lin3e9_inv lin3e11_inv lin3e8_arith lin3e18_geo lin3e18_inv lin3e26_step lin3e26_chk.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
Variables (h : nat) (c cr K Rlo : Z).
Hypothesis Hres : (cr + 255 * c) mod mZ h = 0.
Hypothesis Hcr0 : 0 <= cr.
Hypothesis HRlo : 0 <= Rlo.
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
