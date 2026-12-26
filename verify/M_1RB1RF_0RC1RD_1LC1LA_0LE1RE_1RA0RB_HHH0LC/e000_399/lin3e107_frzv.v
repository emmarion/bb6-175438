From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_vb lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma tch_last00 D0 : forall D D' j, tch D0 D D' j -> forall B, D = B ++ [0; 0] -> exists B', D' = B' ++ [0; 0].
Proof.
  intros D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros B EB; [eauto|]. subst D.
  rewrite dsc_app in E. destruct (dsc (rev D0) B) as [Dt|K2|]; try discriminate. injection E as E.
  destruct (app_split_tail D0 Dt D1 [0; 0] (eq_sym E) ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & _).
  exact (IH B1 E1).
Qed.
Lemma dsc_end00 K B Kf : dsc K (B ++ [0; 0]) = DEnd Kf -> exists K', Kf = 0 :: 0 :: K'.
Proof. rewrite dsc_app. destruct (dsc K B); try discriminate. cbn. intro H; injection H as <-. eauto. Qed.
Lemma dsc_end2 K B Kf : dsc K (B ++ [2]) = DEnd Kf -> exists K', Kf = 0 :: K'.
Proof.
  rewrite dsc_app. destruct (dsc K B) as [Dt|Kb|]; try discriminate. cbn [dsc Nat.leb].
  destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
  cbn. intro H; injection H as <-. eauto.
Qed.
Lemma tch_last2 D0 : forall D D' j, tch D0 D D' j -> forall B x, D = B ++ [x] -> x = 0 \/ x = 2 -> exists B' x', D' = B' ++ [x'] /\ (x' = 0 \/ x' = 2).
Proof.
  intros D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros B x EB Hx; [eauto|]. subst D.
  rewrite dsc_app in E. destruct (dsc (rev D0) B) as [Dt|K2|]; try discriminate.
  - injection E as E.
    destruct (app_split_tail D0 Dt D1 [x] (eq_sym E) ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & _).
    exact (IH B1 x E1 Hx).
  - destruct Hx as [-> | ->]; [discriminate E|]. cbn [dsc Nat.leb] in E.
    destruct K2 as [|[|p] K']; try discriminate E.
    + destruct K' as [|pp K'']; discriminate E.
    + cbn [Nat.leb Nat.sub] in E. injection E as E. rewrite Nat.sub_0_r in E.
      assert (E' : D0 ++ D1 = (rev K' ++ [p]) ++ [0]) by (rewrite <- app_assoc; symmetry; exact E).
      destruct (app_split_tail D0 _ D1 [0] E' ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & _).
      exact (IH B1 0 E1 (or_introl eq_refl)).
Qed.
Lemma preV00 B m : Inv (B ++ [0; 0]) -> potD 1 (B ++ [0; 0]) <= m ->
  exists j K1c B' lo', AK (0 :: 0 :: K1c) /\ st (0 :: 0 :: K1c) = fin (B ++ [0; 0]) /\ length K1c = length B /\
    potD 1 (rev (0 :: 0 :: K1c)) <= m /\
    mcontact (enc (2 :: B')) (tailOf lo') 1 = Some (enc (2 :: rev K1c ++ [2]), t1, 0) /\
    forall l0 n r, cfgR l0 n (enc (2 :: B)) (tc t11 *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: B')) (tc (tailOf lo') *> r).
Proof.
  intros HI Hm.
  assert (Hne : B ++ [0; 0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT [] m (B ++ [0; 0]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V [] ltac:(constructor) _ _ _ P0 _ _ eq_refl ltac:(lia)) as (B' & lo' & EB & Hl' & R).
  destruct (tch_last00 [] _ _ _ P0 B eq_refl) as (B2 & EB2).
  cbn [rev] in P5. rewrite app_nil_r in P5.
  assert (E' : dsc [] (B' ++ [lo'; 0]) = DEnd K1) by (rewrite <- EB; exact P5).
  assert (LD : length D' = length B + 2) by (rewrite P3, length_app; cbn [length]; lia).
  destruct (vend _ _ _ 1 Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  assert (E2 : exists K', K1 = 0 :: 0 :: K') by (rewrite EB2 in P5; exact (dsc_end00 _ _ _ P5)).
  destruct E2 as (K' & EK2). rewrite EK2 in EK. injection EK as <- <-.
  subst K1.
  exists j, K', B', lo'. split; [exact P6|]. split; [congruence|].
  split; [cbn [length] in P8; lia|]. split; [lia|]. split; [|exact R].
  change (enc (2 :: B')) with (Tp :: T1 :: enc B'). cbn [mcontact]. rewrite HS, HM, (v2W_walk 0 1 K' ltac:(lia) ltac:(lia)).
  reflexivity.
Qed.
Lemma preP2 B m T : Inv (B ++ [2]) -> potD 1 (B ++ [2]) <= m ->
  exists j K3 D', AK (0 :: K3) /\ st (0 :: K3) = fin (B ++ [2]) /\ length K3 = length B /\ potD 1 (rev (0 :: K3)) <= m /\
    sweepE [3] (enc D') = End (stkL (0 :: K3)) /\
    forall l n r, cfgR l n (enc (2 :: B ++ [2])) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D')) (tc T *> r).
Proof.
  intros HI Hm. assert (Hne : B ++ [2] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT [] m (B ++ [2]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_last2 [] _ _ _ P0 B 2 eq_refl (or_intror eq_refl)) as (B' & x' & EB & Hx). cbn [rev] in P5. rewrite app_nil_r in P5.
  assert (LD : length D' = length B + 1) by (rewrite P3, length_app; cbn [length]; lia).
  destruct K1 as [|k K2]; [cbn [length] in P8; lia|].
  assert (k = 0).
  { rewrite EB in P5. destruct Hx as [-> | ->]; [destruct (dsc_end0 _ _ _ P5) as (K' & EK)|destruct (dsc_end2 _ _ _ P5) as (K' & EK)]; congruence. }
  subst k. exists j, K2, D'. split; [exact P6|]. split; [congruence|]. split; [cbn [length] in P8; lia|]. split; [lia|].
  split; [exact (sweep_end _ _ P5)|]. intros l n r. exact (tch_P [] T ltac:(constructor) _ _ _ P0 l n r).
Qed.
Lemma dn_vA l K1c P : l <= 1 -> AK (0 :: l :: K1c) -> (6 <= fst (st (0%nat :: l :: K1c)))%Z -> (0 <= snd (st (0%nat :: l :: K1c)))%Z ->
  potD 1 (rev (0 :: l :: K1c)) <= P ->
  Inv ((rev K1c ++ [l + 2]) ++ [0; 0]) /\
  fin ((rev K1c ++ [l + 2]) ++ [0; 0]) = (2 * snd (st (0%nat :: l :: K1c)) + 8, 2 * fst (st (0%nat :: l :: K1c)) - 7)%Z /\
  potD 1 ((rev K1c ++ [l + 2]) ++ [0; 0]) <= 2 * length K1c * P + 4 * (length K1c + 1).
Proof.
  intros Hl. cbn [AK st]. intros (_ & _ & HA). destruct (st K1c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2 HP.
  pose proof (hf_spec (l + 2)).
  assert (HJ : J K1c [l + 2; 0; 0]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step. change (hf 0) with 0%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. rewrite <- app_assoc. cbn [app]. split; [exact I1|]. split.
  - rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. f_equal; lia.
  - replace (rev K1c ++ [l + 2; 0; 0]) with (rev (0 :: 0 :: (l + 2) :: K1c)) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length Nat.sub] in *.
    pose proof (potK_exs K1c false) as Q1. pose proof (exs_potK K1c true) as Q2.
    assert (Q3 : 2 * length K1c * exs K1c <= 2 * length K1c * P) by (apply Nat.mul_le_mono_l; lia).
    nia.
Qed.
Lemma dn_vB K2c P : AK (0 :: 0 :: K2c) -> (6 <= fst (st (0%nat :: 0%nat :: K2c)))%Z -> potD 1 (rev (0 :: 0 :: K2c)) <= P ->
  Inv (rev K2c ++ [2]) /\
  (2 * fst (fin (rev K2c ++ [2%nat])) = snd (st (0%nat :: 0%nat :: K2c)) + 3 /\
   2 * snd (fin (rev K2c ++ [2%nat])) = fst (st (0%nat :: 0%nat :: K2c)) - 4)%Z /\
  potD 1 (rev K2c ++ [2]) <= 2 * length K2c * P + 4 * (length K2c + 1).
Proof.
  cbn [AK st]. intros (_ & _ & HA). destruct (st K2c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 HP.
  assert (HJ : J K2c [2]).
  { split; [exact HA|]. rewrite ES. cbn [AD fst]. change (hf 2) with 1%Z. split; [lia|exact I]. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - change (rev K2c ++ [2]) with (rev (2 :: K2c)). rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length] in HP.
    pose proof (potK_exs K2c false) as Q1. pose proof (exs_potK K2c true) as Q2.
    assert (Q3 : 2 * length K2c * exs K2c <= 2 * length K2c * P) by (apply Nat.mul_le_mono_l; lia).
    nia.
Qed.
Lemma pot_rev_exs K : potD 1 (rev K) <= 2 * length K * (exs K + 1).
Proof.
  destruct K as [|f K']; [cbn; lia|]. rewrite pot_zip1. cbn [exs length].
  pose proof (potK_exs K' false) as Q1.
  assert (Q2 : 2 * length K' * exs K' <= 2 * S (length K') * (f - 1 + exs K' + 1)) by (apply Nat.mul_le_mono; lia).
  nia.
Qed.
Lemma dn_vC K3 P : AK (0 :: K3) -> potD 1 (rev (0 :: K3)) <= P ->
  Inv (rev K3) /\ (2 * fs (rev K3) = snd (st (0%nat :: K3)) - 1)%Z /\ potD 1 (rev K3) <= 2 * length K3 * (P + 1).
Proof.
  cbn [AK st]. intros (_ & HA) HP. destruct (st K3) as [s t] eqn:ES. unfold step. cbn [fst snd].
  destruct (J_unzip K3 [] (conj HA I)) as [I1 I2]. rewrite app_nil_r in I1, I2. split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD fst]. lia.
  - rewrite pot_zip1 in HP. cbn [potK] in HP. pose proof (exs_potK K3 false) as Q. pose proof (pot_rev_exs K3) as Q2.
    assert (Q3 : 2 * length K3 * (exs K3 + 1) <= 2 * length K3 * (P + 1)) by (apply Nat.mul_le_mono_l; lia).
    lia.
Qed.
Definition mvn (n0 q : nat) : nat := 2 * (n0 + 1) * (2 * (n0 + 1) * (2 * n0 * q + 4 * (n0 + 1)) + 4 * (n0 + 2) + 1).
Section FrzV.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Definition fzV (r : side) : side := [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r.
Lemma wake_touch D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind p' g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (life_walk2 p' Y Hp EY N g HN (1 :: rev K3) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
Lemma frzV_core B0 lo P0 : lo <= 2 -> Inv (B0 ++ [lo; 0]) -> potD 1 (B0 ++ [lo; 0]) <= P0 ->
  (6 <= fst (fin (B0 ++ [lo; 0%nat])))%Z -> (0 <= snd (fin (B0 ++ [lo; 0%nat])))%Z ->
  exists j K3, Inv (rev K3) /\ (2 * fs (rev K3) = snd (fin (B0 ++ [lo; 0%nat])) + 1)%Z /\ length K3 = length B0 + 1 /\
    potD 1 (rev K3) <= mvn (length B0) P0 /\
    forall l n r, cfgR l n (enc (2 :: B0)) (tc (tailOf lo) *> [S0]^^1 *> fzV ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind p' g r).
Proof.
  intros Hlo HS1 HS2 HS3 HS4.
  destruct (preV_core [] B0 lo 1 P0 ltac:(constructor) Hlo ltac:(lia) HS1 HS2)
    as (j & l & K1c & B' & lo' & Hl & B1 & B2 & B3 & B4 & EM & R1).
  rewrite <- B2 in HS3, HS4.
  destruct (dn_vA l K1c P0 Hl B1 HS3 HS4 B4) as (I1 & I2 & I3).
  set (m1 := 2 * length K1c * P0 + 4 * (length K1c + 1)) in *.
  destruct (preV00 (rev K1c ++ [l + 2]) m1 I1 I3) as (j2 & K2c & B2' & lo2' & C1 & C2 & C3 & C4 & EM2 & R2).
  assert (LK2 : length K2c = length K1c + 1) by (rewrite C3, length_app, length_rev; cbn [length]; lia).
  assert (C5 : (6 <= fst (st (0%nat :: 0%nat :: K2c)))%Z) by (rewrite C2, I2; cbn [fst]; clear - HS4; lia).
  destruct (dn_vB K2c m1 C1 C5 C4) as (J1 & [J2 J2'] & J3).
  set (m2 := 2 * length K2c * m1 + 4 * (length K2c + 1)) in *.
  destruct (preP2 (rev K2c) m2 t1 J1 J3) as (j3 & K3 & D3 & E1 & E2 & E3 & E4 & E5 & R3).
  destruct (dn_vC K3 m2 E1 E4) as (F1 & F2 & F3).
  exists (j3 + 1 + (1 + j2) + (1 + j)), K3. split; [exact F1|].
  split; [rewrite F2, E2, <- B2; rewrite C2, I2 in J2'; cbn [snd fst] in J2'; lia|].
  split; [rewrite E3, length_rev; lia|].
  split.
  { assert (LK3 : length K3 = length K2c) by (rewrite E3, length_rev; reflexivity).
    unfold mvn. subst m2 m1. rewrite LK3, LK2, B3 in F3. replace (length B0 + 2) with (length B0 + 1 + 1) by lia. exact F3. }
  intros l0 n r. cbn [app] in R1, EM.
  eapply evstep_trans; [apply R1|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S1] *> rs (T1 :: T0 :: T1 :: Y) ([S0]^^(N + g) *> r)) EM) as RC.
  cbn [vdg vT vc] in RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  change (tc t1 *> [S1] *> rs (T1 :: T0 :: T1 :: Y) ([S0]^^(N + g) *> r))
    with (tc t11 *> [S0]^^1 *> mk6 *> [S0]^^0 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)).
  eapply evstep_trans; [apply R2|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j2 + (3 + (3 * j + n))) (rs (T1 :: Y) ([S0]^^(N + g) *> r)) EM2) as RC2.
  eapply evstep_trans; [apply progress_evstep; exact RC2|].
  eapply evstep_trans; [apply R3|].
  eapply evstep_trans; [apply progress_evstep; exact (wake_touch D3 K3 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j2) + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j2 + (3 + (3 * j + n)))))) by lia.
  apply evstep_refl.
Qed.
Theorem frozen_V_g1_law_hd h X : h <= 1 -> X <> [] -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mvn (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mvn (2 * length X) (length X) + 1) + 12 * length X + 3 <= 6 * Lp p' ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - 1) - 1 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mvn (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^1 *> fzV ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind p' g r).
Proof.
  intros Hh HX HE HS HR. destruct (snoc_ex X HX) as (u & y & EX).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  assert (ED : [h] ++ dg X ++ [0] = ([h] ++ dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length ([h] ++ dg u ++ [phi_ y]) = 2 * length X).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (frzV_core ([h] ++ dg u ++ [phi_ y]) (plo y) (length X) (plo_le y) S1 S2
              ltac:(h01 h; lia) ltac:(h01 h; lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] (rev K3) (mvn (2 * length X) (length X)) (length X) (or_introl eq_refl) eq_refl F1 F4
              ltac:(rewrite length_rev; lia) LX ltac:(h01 h; lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p' - 3) with (c + (6 * Lp p' - 3 - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
Theorem frozen_V_g1_law_nil X : 2 <= length X -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mvn (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mvn (2 * length X - 1) (length X) + 1) + 32 * length X + 3 <= 6 * Lp p' ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - 1) - 1 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mvn (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^1 *> fzV ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind p' g r).
Proof.
  intros LX HE HS HR. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (snoc_ex X HX) as (u & y & EX).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length (dg u ++ [phi_ y]) = 2 * length X - 1).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (frzV_core (dg u ++ [phi_ y]) (plo y) (length X) (plo_le y) S1 S2 ltac:(lia) ltac:(lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c tE (rev K3) (mvn (2 * S (length X') - 1) (S (length X'))) (length X') (or_introl eq_refl) F1 F4
              ltac:(rewrite length_rev; lia) ltac:(lia) ltac:(lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [lia|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; h01 h; lia|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p' - 3) with (c + (6 * Lp p' - 3 - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End FrzV.
