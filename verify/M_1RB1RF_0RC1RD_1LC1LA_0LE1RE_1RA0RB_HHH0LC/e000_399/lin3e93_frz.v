From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_wake lin3e51_wakef lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fbehind (p g : nat) (r : side) : side := trainR (dts p) (Db *> [S0]^^g *> r).
Section Frz.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Lemma frz_g1 D K l n r : sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S0]^^1 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K ++ [1])) ([S0]^^(6 * Lp p) *> fbehind p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|]. rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walk p (fzr p) Hp (fzr_eq p) N g HN (1 :: rev K) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
Lemma frz_g3 D b K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: b :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S0]^^3 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3 ++ [S b; 1; 1])) ([S0]^^(6 * Lp p) *> fbehind p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
  change (tc tE *> [S0]^^3 *> fzB p ([S0]^^(N + g) *> r)) with ([S0; S0] *> [S0] *> [S1]^^7 *> rs (T1 :: fzr p) ([S0]^^(N + g) *> r)).
  eapply evstep_trans; [apply st_merge_end|].
  change (3 :: S (2 + b) :: stkL K3) with (stkL (1 :: S b :: K3)). rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walk p (fzr p) Hp (fzr_eq p) N g HN (1 :: rev (1 :: S b :: K3)) l (3 + n) r); discriminate|].
  replace (inc_head ((1 :: rev (1 :: S b :: K3)) ++ [1])) with (2 :: rev K3 ++ [S b; 1; 1])
    by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
  apply evstep_refl.
Qed.
Lemma dn_f1 K2 P : AK (0 :: K2) -> (0 <= fst (st (0%nat :: K2)))%Z -> potD 1 (rev (0 :: K2)) <= P ->
  Inv (rev (0 :: K2) ++ [1]) /\ fs (rev (0 :: K2) ++ [1]) = (1 + 2 * snd (st (0%nat :: K2)))%Z /\
  potD 1 (rev (0 :: K2) ++ [1]) <= 2 * length K2 * P + 2 * (length K2 + 2).
Proof.
  intros HA H1 HP.
  assert (HJ : J (0 :: K2) [1]) by (split; [exact HA|cbn [AD]; change (hf 1) with 0%Z; split; [exact H1|exact I]]).
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2. destruct (st (0 :: K2)) as [s t]. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - change (rev (0 :: K2) ++ [1]) with (rev (1 :: 0 :: K2)). rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length] in *.
    pose proof (potK_exs K2 true) as Q1. pose proof (exs_potK K2 false) as Q2.
    assert (Q3 : 2 * length K2 * exs K2 <= 2 * length K2 * P) by (apply Nat.mul_le_mono_l; lia).
    lia.
Qed.
Lemma dn_f3 b K3 P : AK (0 :: b :: K3) -> (4 <= fst (st (0%nat :: b :: K3)))%Z -> (0 <= snd (st (0%nat :: b :: K3)))%Z ->
  potD 1 (rev (0 :: b :: K3)) <= P ->
  Inv (rev K3 ++ [S b; 1; 1]) /\ fs (rev K3 ++ [S b; 1; 1]) = (2 * snd (st (0%nat :: b :: K3)) + 3)%Z /\
  potD 1 (rev K3 ++ [S b; 1; 1]) <= 2 * (length K3 + 1) * (P + 1) + 2 * length K3 * P + 2 * (length K3 + 3).
Proof.
  cbn [AK st]. intros (_ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2 HP.
  pose proof (hf_spec b). pose proof (hf_spec (S b)).
  assert (HJ : J (S b :: K3) [1; 1]).
  { split; [cbn [AK]; rewrite ES; cbn [fst]; split; [lia|exact HA]|]. cbn [st]. rewrite ES. cbn [AD]. unfold step.
    change (hf 1) with 0%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2].
  assert (EL : rev (S b :: K3) ++ [1; 1] = rev K3 ++ [S b; 1; 1]) by (cbn [rev]; rewrite <- app_assoc; reflexivity).
  rewrite EL in I1, I2. split; [exact I1|]. split.
  - unfold fs. rewrite I2. cbn [st]. rewrite ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - replace (rev K3 ++ [S b; 1; 1]) with (rev (1 :: 1 :: S b :: K3)) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length Nat.sub] in *.
    pose proof (potK_exs K3 false) as Q1. pose proof (exs_potK K3 true) as Q2.
    assert (Q3 : 2 * length K3 * exs K3 <= 2 * length K3 * P) by (apply Nat.mul_le_mono_l; lia).
    assert (Q4 : 2 * S (length K3) * (b - 0) <= 2 * (length K3 + 1) * (P + 1)) by (apply Nat.mul_le_mono; lia).
    lia.
Qed.
Definition mf (q : nat) : nat := 2 * (2 * q + 1) * (q + 1) + 4 * q * q + 4 * q + 8.
Theorem frozen_tE_g1_law_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 14 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 1) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^1 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof.
  intros Hh HE HS HR. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  assert (F1 : (0 <= fst (st (0%nat :: K2)))%Z) by (h01 h; lia).
  destruct (dn_f1 K2 (length X) B1 F1 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (0 :: K2) ++ [1]) <= mf (length X)) by (unfold mf; rewrite LK in I3; nia).
  destruct (finish tE [] (rev (0 :: K2) ++ [1]) (mf (length X)) (1 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frz_g1 D' (0 :: K2) l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Theorem frozen_tE_g1_law_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 10 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 1) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^1 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof.
  intros LX HE HS HR. pose proof (Inv_dg0 X HE) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  destruct (dn_f1 K2 (length X) B1 ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (0 :: K2) ++ [1]) <= mf (length X)) by (unfold mf; rewrite LK in I3; nia).
  destruct (finish2c tE (rev (0 :: K2) ++ [1]) (mf (length X)) (length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), cf. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frz_g1 D' (0 :: K2) l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Theorem frozen_tE_g3_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 10 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 3) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^3 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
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
  destruct (dn_f3 b K3 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K3 ++ [S b; 1; 1]) <= mf (length X)) by (unfold mf; nia).
  destruct (finish tE [] (rev K3 ++ [S b; 1; 1]) (mf (length X)) (1 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frz_g3 D' b K3 l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Theorem frozen_tE_g3_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 6 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 3) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^3 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof.
  intros LX HE HS HR. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_f3 b K3 (length X) B1 ltac:(lia) ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K3 ++ [S b; 1; 1]) <= mf (length X)) by (unfold mf; nia).
  destruct (finish2c tE (rev K3 ++ [S b; 1; 1]) (mf (length X)) (length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), cf. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frz_g3 D' b K3 l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
End Frz.
