From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d28_dd lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e88_dec lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endw.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma preP_core B m T : Inv (B ++ [0]) -> potD 1 (B ++ [0]) <= m ->
  exists j K2 D', AK (0 :: K2) /\ st (0 :: K2) = fin (B ++ [0]) /\ length K2 = length B /\ potD 1 (rev (0 :: K2)) <= m /\
    sweepE [3] (enc D') = End (stkL (0 :: K2)) /\
    forall l n r, cfgR l n (enc (2 :: B ++ [0])) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D')) (tc T *> r).
Proof.
  intros HI Hm. assert (Hne : B ++ [0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT [] m (B ++ [0]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_last [] _ _ _ P0 B eq_refl) as (B' & EB). cbn [rev] in P5. rewrite app_nil_r in P5.
  assert (LD : length D' = length B + 1) by (rewrite P3, length_app; cbn [length]; lia).
  destruct K1 as [|k K2]; [cbn [length] in P8; lia|].
  assert (k = 0). { rewrite EB in P5. destruct (dsc_end0 _ _ _ P5) as (K' & EK). congruence. }
  subst k. exists j, K2, D'. split; [exact P6|]. split; [congruence|]. split; [cbn [length] in P8; lia|]. split; [lia|].
  split; [exact (sweep_end _ _ P5)|]. intros l n r. exact (tch_P [] T ltac:(constructor) _ _ _ P0 l n r).
Qed.
Definition md (q : nat) : nat := 2 * (2 * q + 1) * (q + 1) + 1.
Lemma dn_t1Dd0 K2 P : AK (0 :: K2) -> (0 <= fst (st (0%nat :: K2)))%Z -> (0 <= snd (st (0%nat :: K2)))%Z -> potD 1 (rev (0 :: K2)) <= P ->
  Inv (rev K2 ++ [0; 0; 0; 0; 2; 0]) /\ fs (rev K2 ++ [0; 0; 0; 0; 2; 0]%nat) = (32 * snd (st (0%nat :: K2)) + 6)%Z /\
  potD 1 (rev K2 ++ [0; 0; 0; 0; 2; 0]) <= 2 * length K2 * P + 1.
Proof.
  intros HA H1 H2 HP. assert (HJ : J (0 :: K2) [0; 0; 0; 2; 0]).
  { split; [exact HA|]. destruct (st (0 :: K2)) as [s t]. cbn [AD fst snd] in *. unfold step. change (hf 0) with 0%Z. change (hf 2) with 1%Z.
    cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2].
  replace (rev K2 ++ [0; 0; 0; 0; 2; 0]) with (rev (0 :: K2) ++ [0; 0; 0; 2; 0]) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
  split; [exact I1|]. split.
  - unfold fs. rewrite I2. destruct (st (0 :: K2)) as [s t]. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite (pot_zip1 K2 0) in HP. cbn [length Nat.even potD potK negb Nat.sub]. rewrite ?Nat.mul_0_r.
    pose proof (potK_exs K2 true) as Q1. pose proof (exs_potK K2 false) as Q2.
    assert (Q3 : 2 * length K2 * exs K2 <= 2 * length K2 * P) by (apply Nat.mul_le_mono_l; lia). lia.
Qed.
Lemma dn_t1Dd2 b K3 P : AK (0 :: b :: K3) -> (4 <= fst (st (0%nat :: b :: K3)))%Z -> (1 <= snd (st (0%nat :: b :: K3)))%Z ->
  potD 1 (rev (0 :: b :: K3)) <= P ->
  Inv (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]) /\ fs (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]%nat) = (32 * snd (st (0%nat :: b :: K3)) + 38)%Z /\
  potD 1 (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]) <= 2 * (length K3 + 1) * (P + 1) + 1.
Proof.
  intros HA0 H1 H2 HP. rewrite (pot_zip1 (b :: K3) 0) in HP. cbn [potK negb] in HP. revert HA0 H1 H2.
  cbn [AK st]. intros (_ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2.
  pose proof (hf_spec b). pose proof (hf_spec (S b)).
  assert (HJ : J (S b :: K3) [1; 0; 0; 0; 2; 0]).
  { split; [cbn [AK]; rewrite ES; cbn [fst]; split; [lia|exact HA]|]. cbn [st]. rewrite ES. cbn [AD]. unfold step.
    change (hf 0) with 0%Z. change (hf 1) with 0%Z. change (hf 2) with 1%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2. cbn [st]. rewrite ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. cbn [length Nat.even potD Nat.sub]. rewrite ?Nat.mul_0_r.
    pose proof (potK_exs (S b :: K3) true) as Q1. pose proof (exs_potK K3 true) as Q2. cbn [exs length] in Q1.
    assert (Q3 : 2 * S (length K3) * (S b - 1 + exs K3) <= 2 * S (length K3) * (P + 1)) by (apply Nat.mul_le_mono_l; lia).
    replace (length K3 + 1) with (S (length K3)) by lia. lia.
Qed.
Lemma oc_t1Dd0 D' K2 : sweepE [3] (enc D') = End (stkL (0 :: K2)) ->
  ocontact (enc (2 :: D')) t1 0 ODd = Some (enc (2 :: rev K2 ++ [0; 0; 0; 0; 2; 0]), tE, 4, 0, None).
Proof.
  intro B6. change (enc (2 :: D')) with (Tp :: T1 :: enc D'). cbn [ocontact]. rewrite B6. cbn [oend o1 o1z d1z option_map pushK].
  wp [0; 0; 0] (0 :: K2) 2 [T0] [0]. cbn [rev]. rewrite <- !app_assoc. reflexivity.
Qed.
Lemma oc_t1Dd2 D' b K3 : sweepE [3] (enc D') = End (stkL (0 :: b :: K3)) ->
  ocontact (enc (2 :: D')) t1 2 ODd = Some (enc (2 :: rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]), tE, 4, 0, None).
Proof.
  intro B6. change (enc (2 :: D')) with (Tp :: T1 :: enc D'). cbn [ocontact]. rewrite B6.
  change (stkL (0 :: b :: K3)) with (2 :: S (S b) :: stkL K3). cbn [oend o1 o1z d1z option_map pushK].
  change (3 :: S (S (S b)) :: stkL K3) with (stkL (1 :: S b :: K3)).
  wp [0; 0; 0] (1 :: S b :: K3) 2 [T0] [0]. cbn [rev]. rewrite <- !app_assoc. reflexivity.
Qed.
Ltac h01 h := destruct h as [|[|h]]; [| |lia]; [change (Z.of_nat 0) with 0%Z in *|change (Z.of_nat 1) with 1%Z in *].
Theorem endword_t1_Dd_g0_law_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 12 * Z.of_nat (length X) + 88 <= 128 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 3 + length X /\
    (Eh [] Z + Z.of_nat c = -32 * Eh [h] X - 48 + 128 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 12 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc tE *> r).
Proof.
  intros Hh HE HS. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  assert (F1 : (0 <= fst (st (0%nat :: K2)))%Z) by (h01 h; lia).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (F2 : (0 <= snd (st (0%nat :: K2)))%Z) by (h01 h; lia).
  destruct (dn_t1Dd0 K2 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K2 ++ [0; 0; 0; 0; 2; 0]) <= md (length X)) by (unfold md; rewrite LK in I3; nia).
  destruct (finish tE [] (rev K2 ++ [0; 0; 0; 0; 2; 0]) (md (length X)) (3 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) (oc_t1Dd0 D' K2 B6)) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
Theorem endword_t1_Dd_g2_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 12 * Z.of_nat (length X) + 88 <= 128 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 3 + length X /\
    (Eh [] Z + Z.of_nat c = -32 * (Eh [h] X - 2) - 48 + 128 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 12 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc tE *> r).
Proof.
  intros Hh HE HS. destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  assert (F1 : (4 <= fst (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (F2 : (1 <= snd (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  destruct (dn_t1Dd2 b K3 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]) <= md (length X)) by (unfold md; replace (length K3) with (2 * length X) in I3 by lia; nia).
  destruct (finish tE [] (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]) (md (length X)) (3 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) (oc_t1Dd2 D' b K3 B6)) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
