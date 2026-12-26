From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3c1_entry lin3e51_wakef lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e54_wake0 lin3e98_frz0 lin3e107_frzv lin3e126_frz2.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma dn_f2 b K3 P : AK (0 :: b :: K3) -> (4 <= fst (st (0%nat :: b :: K3)))%Z -> (0 <= snd (st (0%nat :: b :: K3)))%Z ->
  potD 1 (rev (0 :: b :: K3)) <= P ->
  Inv (rev K3 ++ [S b; 1; 0]) /\ fs (rev K3 ++ [S b; 1; 0]) = (2 * snd (st (0%nat :: b :: K3)) + 2)%Z /\
  potD 1 (rev K3 ++ [S b; 1; 0]) <= 2 * (length K3 + 1) * (P + 1) + 2 * length K3 * P + 2 * (length K3 + 3).
Proof.
  cbn [AK st]. intros (_ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2 HP.
  pose proof (hf_spec b). pose proof (hf_spec (S b)).
  assert (HJ : J (S b :: K3) [1; 0]).
  { split; [cbn [AK]; rewrite ES; cbn [fst]; split; [lia|exact HA]|]. cbn [st]. rewrite ES. cbn [AD]. unfold step.
    change (hf 1) with 0%Z. change (hf 0) with 0%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2].
  assert (EL : rev (S b :: K3) ++ [1; 0] = rev K3 ++ [S b; 1; 0]) by (cbn [rev]; rewrite <- app_assoc; reflexivity).
  rewrite EL in I1, I2. split; [exact I1|]. split.
  - unfold fs. rewrite I2. cbn [st]. rewrite ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - replace (rev K3 ++ [S b; 1; 0]) with (rev (0 :: 1 :: S b :: K3)) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length Nat.sub] in *.
    pose proof (potK_exs K3 false) as Q1. pose proof (exs_potK K3 true) as Q2.
    assert (Q3 : 2 * length K3 * exs K3 <= 2 * length K3 * P) by (apply Nat.mul_le_mono_l; lia).
    assert (Q4 : 2 * S (length K3) * (b - 0) <= 2 * (length K3 + 1) * (P + 1)) by (apply Nat.mul_le_mono; lia).
    lia.
Qed.
Section FrzB.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Theorem frozen_tE_g0_law_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf0 (length X)) + 1) + 32 * Z.of_nat (length X) + 12 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf0 (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * Eh [] X - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf0 (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> fzB p ([S0]^^(N + g) *> r)) -[tm]->+
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind0 p g r).
Proof.
  intros LX HE HS HR. pose proof (Inv_dg0 X HE) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  destruct (lin3e98_frz0.dn_f0 p Hp N HN K2 (length X) B1 ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (0 :: K2) ++ [0]) <= mf0 (length X)) by (unfold lin3e98_frz0.mf0; rewrite LK in I3; nia).
  destruct (finish2c tE (rev (0 :: K2) ++ [0]) (mf0 (length X)) (length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), cf. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (lin3e98_frz0.frz_g0 p Hp N g HN D' (0 :: K2) l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Lemma frz_g2 D b K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: b :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S0]^^2 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3 ++ [S b; 1; 0])) ([S0]^^(6 * Lp p) *> fbehind p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
  change (tc tE *> [S0]^^2 *> fzB p ([S0]^^(N + g) *> r)) with ([S0; S0] *> [S1]^^7 *> rs (T1 :: fzr p) ([S0]^^(N + g) *> r)).
  eapply evstep_trans; [apply st_merge_end|].
  change (3 :: S (2 + b) :: stkL K3) with (stkL (1 :: S b :: K3)). rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walk0 p (fzr p) Hp (fzr_eq p) N g HN (1 :: rev (1 :: S b :: K3)) l (3 + n) r); discriminate|].
  replace (inc_head ((1 :: rev (1 :: S b :: K3)) ++ [0])) with (2 :: rev K3 ++ [S b; 1; 0])
    by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
  apply evstep_refl.
Qed.
Theorem frozen_tE_g2_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 12 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 2) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^2 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof.
  intros Hh HE HS HR. destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (F1 : (4 <= fst (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  assert (F2 : (0 <= snd (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  destruct (dn_f2 b K3 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K3 ++ [S b; 1; 0]) <= mf (length X)) by (unfold mf; nia).
  destruct (finish tE [] (rev K3 ++ [S b; 1; 0]) (mf (length X)) (1 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frz_g2 D' b K3 l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Theorem frozen_tE_g2_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 8 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 2) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^2 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof.
  intros LX HE HS HR. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_f2 b K3 (length X) B1 ltac:(lia) ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K3 ++ [S b; 1; 0]) <= mf (length X)) by (unfold mf; nia).
  destruct (finish2c tE (rev K3 ++ [S b; 1; 0]) (mf (length X)) (length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), cf. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frz_g2 D' b K3 l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
End FrzB.
Lemma k10_stack Y D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S1] *> lin3e107_frzv.fzV Y r) -[tm]->* cfgR l m (enc (inc_head D ++ [0; 0; 2])) (tc t1 *> rs (T1 :: Y) r).
Proof.
  intro HD. unfold lin3e107_frzv.fzV.
  change ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r) with (rs [T0; T0] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> rs (T1 :: Y) r)).
  eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|].
  eapply evstep_trans; [apply k12_contact|].
  assert (HW : walk (2 :: stk D) [T1; Tp; T1] = Some (enc (inc_head D) ++ [T0; T0; Tp; T1])).
  { cbn [walk Nat.leb nz andb wstep Nat.sub repeat app tl0]. rewrite walk_stk by (try reflexivity; exact HD). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_introl eq_refl)))|].
  replace (enc (inc_head D ++ [0; 0; 2])) with (enc (inc_head D) ++ [T0; T0; Tp; T1])
    by (rewrite !enc_app; cbn [enc dt repeat app]; reflexivity).
  apply evstep_refl.
Qed.
Lemma frz0_contact Y D K l n r : sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> lin3e107_frzv.fzV Y r) -[tm]->+
  cfgR l (3 + n) (enc (2 :: (rev K ++ [0; 0]) ++ [2])) (tc t1 *> rs (T1 :: Y) r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk.
  change (tc t1 *> lin3e107_frzv.fzV Y r) with ([S1] *> lin3e107_frzv.fzV Y r).
  eapply evstep_trans; [apply (k10_stack Y (1 :: rev K) l (3 + n) r); discriminate|].
  replace (inc_head (1 :: rev K) ++ [0; 0; 2]) with (2 :: (rev K ++ [0; 0]) ++ [2])
    by (cbn [inc_head app]; rewrite <- !app_assoc; reflexivity).
  apply evstep_refl.
Qed.
Lemma dn_k10 b K3 P : AK (0 :: b :: K3) -> (0 <= fst (st (0%nat :: b :: K3)))%Z -> (0 <= snd (st (0%nat :: b :: K3)))%Z ->
  potD 1 (rev (0 :: b :: K3)) <= P ->
  Inv ((rev K3 ++ [b; 0; 0; 0]) ++ [2]) /\
  fin ((rev K3 ++ [b; 0; 0; 0]) ++ [2%nat]) = (8 * snd (st (0%nat :: b :: K3)) + 4, 8 * fst (st (0%nat :: b :: K3)) + 3)%Z /\
  potD 1 ((rev K3 ++ [b; 0; 0; 0]) ++ [2]) <= 2 * (length K3 + 1) * (P + 1) + 2 * length K3 * P + 4 * (length K3 + 5).
Proof.
  cbn [AK st]. intros (HZ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2 HP.
  pose proof (hf_spec b).
  assert (HJ : J K3 [b; 0; 0; 0; 2]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step. change (hf 2) with 1%Z. change (hf 0) with 0%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. rewrite <- app_assoc. cbn [app]. split; [exact I1|]. split.
  - rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. f_equal; lia.
  - replace (rev K3 ++ [b; 0; 0; 0; 2]) with (rev (2 :: 0 :: 0 :: 0 :: b :: K3)) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length Nat.sub] in *.
    pose proof (potK_exs K3 false) as Q1. pose proof (exs_potK K3 true) as Q2. pose proof (potK_exs K3 true) as Q1'. pose proof (exs_potK K3 false) as Q2'.
    assert (Q3 : 2 * length K3 * exs K3 <= 2 * length K3 * P) by (apply Nat.mul_le_mono_l; lia).
    assert (Q4 : 2 * S (length K3) * (b - 0) <= 2 * (length K3 + 1) * (P + 1)) by (apply Nat.mul_le_mono; lia).
    lia.
Qed.
Section Frz0K.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Lemma frz0_core B P0 : Inv (B ++ [0]) -> potD 1 (B ++ [0]) <= P0 -> 1 <= length B ->
  (0 <= fst (fin (B ++ [0%nat])))%Z -> (0 <= snd (fin (B ++ [0%nat])))%Z ->
  exists j K3, Inv (rev K3) /\ (fs (rev K3) = 4 * fst (fin (B ++ [0%nat])) + 1)%Z /\ length K3 = length B + 3 /\
    potD 1 (rev K3) <= mk2 (length B) P0 /\
    forall l n r, cfgR l n (enc (2 :: B ++ [0])) (tc t1 *> lin3e107_frzv.fzV Y ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind p' g r).
Proof.
  intros HS1 HS2 LB HS3 HS4.
  destruct (preP_core B P0 t1 HS1 HS2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in HS3, HS4.
  destruct K2 as [|b K3]; [cbn [length] in B3; lia|]. cbn [length] in B3.
  destruct (dn_k10 b K3 P0 B1 HS3 HS4 B4) as (I1 & I2 & I3).
  set (m1 := 2 * (length K3 + 1) * (P0 + 1) + 2 * length K3 * P0 + 4 * (length K3 + 5)) in *.
  destruct (preP2 (rev K3 ++ [b; 0; 0; 0]) m1 t1 I1 I3) as (j3 & K4 & D3 & E1 & E2 & E3 & E4 & E5 & R3).
  destruct (dn_vC K4 m1 E1 E4) as (F1 & F2 & F3).
  assert (LK4 : length K4 = length B + 3) by (rewrite E3, length_app, length_rev; cbn [length]; lia).
  exists (j3 + 1 + (1 + j)), K4. split; [exact F1|].
  split; [rewrite <- B2; rewrite E2, I2 in F2; cbn [snd] in F2; lia|]. split; [exact LK4|].
  split.
  { unfold mk2. subst m1. rewrite LK4 in F3. replace (length K3) with (length B - 1) in F3 by lia.
    eapply Nat.le_trans; [exact F3|]. apply Nat.mul_le_mono; [lia|].
    assert (2 * (length B - 1 + 1) * (P0 + 1) <= 2 * (length B + 1) * (P0 + 1)) by (apply Nat.mul_le_mono_r; lia).
    assert (2 * (length B - 1) * P0 <= 2 * length B * P0) by (apply Nat.mul_le_mono_r; lia). lia. }
  intros l0 n r.
  eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frz0_contact Y D' (0 :: b :: K3) l0 (3 * j + n) _ B6)|].
  replace ((rev (0 :: b :: K3) ++ [0; 0]) ++ [2]) with ((rev K3 ++ [b; 0; 0; 0]) ++ [2])
    by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
  eapply evstep_trans; [apply R3|].
  eapply evstep_trans; [apply progress_evstep; exact (wake_touch p' Y Hp EY N g HN D3 K4 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j + n)))) by lia.
  apply evstep_refl.
Qed.
Theorem frozen_t1_g0_law_hd h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * Eh [h] X + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> lin3e107_frzv.fzV Y ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind p' g r).
Proof.
  intros Hh HX HE HS HR. set (M := mk2 (2 * length X + 1) (length X)) in *. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  rewrite app_assoc in S1, S2, S3, S4.
  assert (LB : length ([h] ++ dg X) = 2 * length X + 1) by (rewrite length_app, dg_len; cbn [length]; lia).
  destruct (frz0_core ([h] ++ dg X) (length X) S1 S2 ltac:(lia) ltac:(h01 h; lia) ltac:(h01 h; lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4. cbn [app] in S3, S4, F2.
  destruct (finish2c tE (rev K3) M (S (length X)) (or_introl eq_refl) F1 F4
              ltac:(rewrite length_rev; lia) ltac:(lia) ltac:(h01 h; lia)) as (h' & Z & k & c & Hh' & A1 & A2 & A3 & A4 & A5 & R).
  exists h', Z, (k + j), c. split; [exact Hh'|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; rewrite ?p4S in A4; h01 h; h01 h'; lia|]. split; [lia|].
  intros l0 n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])).
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p' - 3) with (c + (6 * Lp p' - 3 - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
Theorem frozen_t1_g0_law_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X) (length X)) + 1) + 12 * Z.of_nat (length X) + 18 <= 4 * Ew X)%Z ->
  4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 15 <= 6 * Lp p' ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [] Z + Z.of_nat c = 4 * Eh [] X + 2)%Z /\ c <= 4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> lin3e107_frzv.fzV Y ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind p' g r).
Proof.
  intros LX HE HS HR. set (M := mk2 (2 * length X) (length X)) in *. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LB : length (dg X) = 2 * length X) by apply dg_len.
  destruct (frz0_core (dg X) (length X) S1 S2 ltac:(lia) ltac:(lia) ltac:(lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] (rev K3) M (S (length X)) (or_introl eq_refl) eq_refl F1 F4
              ltac:(rewrite length_rev; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; lia|]. split; [lia|].
  intros l0 n r. change (regP [] X) with (enc (2 :: dg X ++ [0])).
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p' - 3) with (c + (6 * Lp p' - 3 - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End Frz0K.
Lemma phiO_last p : 1 <= p -> phiO p (2 * Lp p - 1) = 2 :: 0 :: dg (blk p (Lp p - 2)) ++ [0].
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5. unfold phiO.
  replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia. reflexivity.
Qed.
Lemma fzr_dg p : 1 <= p -> fzr p = T0 :: enc (dg (blk p (Lp p - 2)) ++ [0]).
Proof.
  intro Hp. pose proof (fzr_eq p) as E. rewrite (phiO_last p Hp) in E.
  change (enc (2 :: 0 :: dg (blk p (Lp p - 2)) ++ [0])) with (Tp :: T1 :: T0 :: enc (dg (blk p (Lp p - 2)) ++ [0])) in E.
  injection E as E. exact E.
Qed.
Lemma vtail_cells lo (r : side) : lo <= 2 -> tc (tailOf lo) *> [S1]^^7 *> r = rs (enc [lo; 0; 0]) r.
Proof. intro H. destruct lo as [|[|[|lo]]]; [reflexivity|reflexivity|reflexivity|lia]. Qed.
Theorem frozen_V_g0_ident p Hd X r : 1 <= p -> X <> [] ->
  rs (regV Hd X) (tc (vtail X) *> fzB p r) = rs (regP Hd (X ++ pC :: pA :: blk p (Lp p - 2))) (tc tE *> r).
Proof.
  intros Hp HX. destruct (exists_last HX) as (X0 & x & ->).
  unfold regV, regP, vbody, vtail, fzB. rewrite removelast_snoc, last_snoc, (fzr_dg p Hp).
  assert (Hlo : plo x <= 2) by (destruct x; cbn; lia).
  rewrite (vtail_cells (plo x) _ Hlo).
  replace ((2 :: Hd) ++ dg ((X0 ++ [x]) ++ pC :: pA :: blk p (Lp p - 2)) ++ [0])
    with ((2 :: Hd ++ dg X0 ++ [phi_ x]) ++ [plo x; 0; 0] ++ [1; 0] ++ (dg (blk p (Lp p - 2)) ++ [0])).
  2:{ destruct x; rewrite !dg_app; cbn [dg pdig phi_ plo]; rewrite ?app_nil_r; cbn [app]; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; cbn [app]; reflexivity. }
  rewrite !enc_app, !rs_app. change (T1 :: T0 :: enc (dg (blk p (Lp p - 2))) ++ enc [0]) with (enc [1; 0] ++ enc (dg (blk p (Lp p - 2))) ++ enc [0]).
  rewrite !rs_app. reflexivity.
Qed.
