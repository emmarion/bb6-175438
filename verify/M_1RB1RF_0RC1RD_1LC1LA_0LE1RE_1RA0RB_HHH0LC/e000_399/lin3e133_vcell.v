From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3c2_coll lin3e51_blife lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3s3_vdesc lin3e52_odd lin3e66_t1w lin3e98_frz0 lin3e107_frzt lin3e107_frzv lin3e126_frz2 lin3e131_frzt1 lin3e131_frzv3 lin3e133_vlife lin3e133_frzb.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Section VCell.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Variable g : nat.
Let dnf0 := lin3e98_frz0.dn_f0 1 (le_n 1) (Nfz 1) (frz_room0 1).
Let dnf1 := lin3e93_frz.dn_f1 1 (le_n 1) (Nfz 1) (frz_room0 1).
Let dnf3 := lin3e93_frz.dn_f3 1 (le_n 1) (Nfz 1) (frz_room0 1).
Let dnt3 := lin3e107_frzt.dn_t3 1 (le_n 1) (Nfz 1) (frz_room0 1).
Let dnt1 := lin3e131_frzt1.dn_t1 1 (le_n 1) (Nfz 1) (frz_room0 1).
Lemma frz_g0 D K l n r : sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^(6 * Lp p) *> fbehindV p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|]. rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walk0V p Y Hp EY (1 :: rev K) l (3 + n) g r); discriminate|].
  apply evstep_refl.
Qed.
Theorem vword_tE_g0_law_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (lin3e98_frz0.mf0 (length X)) + 1) + 12 * Z.of_nat (length X) + 16 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (lin3e98_frz0.mf0 (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * Eh [h] X - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (lin3e98_frz0.mf0 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->+
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof.
  intros Hh HE HS HR. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  assert (F1 : (0 <= fst (st (0%nat :: K2)))%Z) by (h01 h; lia).
  destruct (dnf0 K2 (length X) B1 F1 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (0 :: K2) ++ [0]) <= lin3e98_frz0.mf0 (length X)) by (unfold lin3e98_frz0.mf0; rewrite LK in I3; nia).
  destruct (finish tE [] (rev (0 :: K2) ++ [0]) (lin3e98_frz0.mf0 (length X)) (1 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (frz_g0 D' (0 :: K2) l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Theorem vword_tE_g0_law_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (lin3e98_frz0.mf0 (length X)) + 1) + 32 * Z.of_nat (length X) + 12 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (lin3e98_frz0.mf0 (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * Eh [] X - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (lin3e98_frz0.mf0 (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->+
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof.
  intros LX HE HS HR. pose proof (Inv_dg0 X HE) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  destruct (dnf0 K2 (length X) B1 ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (0 :: K2) ++ [0]) <= lin3e98_frz0.mf0 (length X)) by (unfold lin3e98_frz0.mf0; rewrite LK in I3; nia).
  destruct (finish2c tE (rev (0 :: K2) ++ [0]) (lin3e98_frz0.mf0 (length X)) (length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), cf. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (frz_g0 D' (0 :: K2) l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Lemma frz_g1 D K l n r : sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K ++ [1])) ([S0]^^(6 * Lp p) *> fbehindV p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|]. rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walkV p Y Hp EY (1 :: rev K) l (3 + n) g r); discriminate|].
  apply evstep_refl.
Qed.
Lemma frz_g3 D b K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: b :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S0]^^3 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3 ++ [S b; 1; 1])) ([S0]^^(6 * Lp p) *> fbehindV p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
  change (tc tE *> [S0]^^3 *> fzW p Y ([S0]^^(NV p + g) *> r)) with ([S0; S0] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (tc (vTl p) *> [S0]^^(NV p + g) *> r)).
  eapply evstep_trans; [apply st_merge_end|].
  change (3 :: S (2 + b) :: stkL K3) with (stkL (1 :: S b :: K3)). rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walkV p Y Hp EY (1 :: rev (1 :: S b :: K3)) l (3 + n) g r); discriminate|].
  replace (inc_head ((1 :: rev (1 :: S b :: K3)) ++ [1])) with (2 :: rev K3 ++ [S b; 1; 1])
    by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
  apply evstep_refl.
Qed.
Theorem vword_tE_g1_law_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 14 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 1) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof.
  intros Hh HE HS HR. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  assert (F1 : (0 <= fst (st (0%nat :: K2)))%Z) by (h01 h; lia).
  destruct (dnf1 K2 (length X) B1 F1 B4) as (I1 & I2 & I3).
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
Theorem vword_tE_g1_law_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 10 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 1) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof.
  intros LX HE HS HR. pose proof (Inv_dg0 X HE) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  destruct (dnf1 K2 (length X) B1 ltac:(lia) B4) as (I1 & I2 & I3).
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
Theorem vword_tE_g3_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 10 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 3) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^3 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof.
  intros Hh HE HS HR. destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (F1 : (4 <= fst (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  assert (F2 : (0 <= snd (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  destruct (dnf3 b K3 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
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
Theorem vword_tE_g3_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 6 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 3) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^3 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof.
  intros LX HE HS HR. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dnf3 b K3 (length X) B1 ltac:(lia) ltac:(lia) B4) as (I1 & I2 & I3).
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
Lemma frz_g2 D b K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: b :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S0]^^2 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3 ++ [S b; 1; 0])) ([S0]^^(6 * Lp p) *> fbehindV p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
  change (tc tE *> [S0]^^2 *> fzW p Y ([S0]^^(NV p + g) *> r)) with ([S0; S0] *> [S1]^^7 *> rs (T1 :: Y) (tc (vTl p) *> [S0]^^(NV p + g) *> r)).
  eapply evstep_trans; [apply st_merge_end|].
  change (3 :: S (2 + b) :: stkL K3) with (stkL (1 :: S b :: K3)). rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walk0V p Y Hp EY (1 :: rev (1 :: S b :: K3)) l (3 + n) g r); discriminate|].
  replace (inc_head ((1 :: rev (1 :: S b :: K3)) ++ [0])) with (2 :: rev K3 ++ [S b; 1; 0])
    by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
  apply evstep_refl.
Qed.
Theorem vword_tE_g2_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 12 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 2) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^2 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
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
Theorem vword_tE_g2_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 8 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 2) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^2 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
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
Lemma t1_frz_stack D l m r : D <> [] ->
  CBr (base l m) (3 :: stk D) [] ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (tc (vTl p) *> [S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head D ++ [8; 0])) (tc t1 *> [S0]^^(6 * Lp p - 6) *> fbehindV p g r).
Proof.
  intro HD. pose proof (Lp_pos p) as HL.
  unfold CBr. cbn [rs].
  change ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (tc (vTl p) *> [S0]^^(NV p + g) *> r))
    with ([S1;S0] *> [S1]^^7 *> rs (T1 :: Y) (tc (vTl p) *> [S0]^^(NV p + g) *> r)).
  eapply evstep_trans; [apply tail_erase|].
  eapply evstep_trans; [exact (contact7 (ls (base l m) (3 :: stk D) <* [S0]) [] Y _)|].
  eapply evstep_trans; [apply (Vlife_tok p Y Hp EY 3); lia|].
  assert (HW : walk (dstkV p ++ [3]) WdV = Some (enc [2] ++ wtlV p)).
  { rewrite walk_app, (walk_dstkV p Hp). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ _ _ HW sPO_WdV)|].
  assert (E1 : CHr (ls (base l m) (3 :: stk D) <* [S0]) [] (enc [2] ++ wtlV p) ([S0]^^g *> r)
               = cfgR (ls (base l m) (stk D)) 3 (enc [2]) ([S0]^^6 *> [S0]^^(6 * Lp p - 6) *> fbehindV p g r)).
  { unfold cfgR, CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp), <- zsplit. replace (6 + (6 * Lp p - 6)) with (6 * Lp p) by lia. reflexivity. }
  rewrite E1.
  set (R := [S0]^^(6 * Lp p - 6) *> fbehindV p g r).
  eapply evstep_trans; [exact (two_die (base l m) (stk D) 3 R)|].
  assert (HW2 : walk (stk D) (repeat Tp 3 ++ [Tp; Tp; Tp; Tp; Tp; T1; T0]) = Some (enc (inc_head D) ++ repeat Tp 7 ++ [T1; T0])).
  { rewrite walk_stk by (try reflexivity; exact HD). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW2 (ex_intro _ _ (or_intror eq_refl)))|].
  replace (enc (inc_head D ++ [8; 0])) with (enc (inc_head D) ++ repeat Tp 7 ++ [T1; T0])
    by (rewrite !enc_app; cbn [enc dt repeat app]; reflexivity).
  apply evstep_refl.
Qed.
Lemma t1_frz_stack2 D l m r : D <> [] ->
  CBr (base l m) (2 :: stk D) [] ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (tc (vTl p) *> [S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head D ++ [7; 0])) (tc t1 *> [S0]^^(6 * Lp p - 6) *> fbehindV p g r).
Proof.
  intro HD. pose proof (Lp_pos p) as HL.
  unfold CBr. cbn [rs].
  change ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (tc (vTl p) *> [S0]^^(NV p + g) *> r))
    with ([S1;S0] *> [S1]^^7 *> rs (T1 :: Y) (tc (vTl p) *> [S0]^^(NV p + g) *> r)).
  eapply evstep_trans; [apply tail_erase|].
  eapply evstep_trans; [exact (contact7 (ls (base l m) (2 :: stk D) <* [S0]) [] Y _)|].
  eapply evstep_trans; [apply (Vlife_tok p Y Hp EY 3); lia|].
  assert (HW : walk (dstkV p ++ [3]) WdV = Some (enc [2] ++ wtlV p)).
  { rewrite walk_app, (walk_dstkV p Hp). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ _ _ HW sPO_WdV)|].
  assert (E1 : CHr (ls (base l m) (2 :: stk D) <* [S0]) [] (enc [2] ++ wtlV p) ([S0]^^g *> r)
               = cfgR (ls (base l m) (stk D)) 2 (enc [2]) ([S0]^^6 *> [S0]^^(6 * Lp p - 6) *> fbehindV p g r)).
  { unfold cfgR, CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp), <- zsplit. replace (6 + (6 * Lp p - 6)) with (6 * Lp p) by lia. reflexivity. }
  rewrite E1.
  set (R := [S0]^^(6 * Lp p - 6) *> fbehindV p g r).
  eapply evstep_trans; [exact (two_die (base l m) (stk D) 2 R)|].
  assert (HW2 : walk (stk D) (repeat Tp 2 ++ [Tp; Tp; Tp; Tp; Tp; T1; T0]) = Some (enc (inc_head D) ++ repeat Tp 6 ++ [T1; T0])).
  { rewrite walk_stk by (try reflexivity; exact HD). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW2 (ex_intro _ _ (or_intror eq_refl)))|].
  replace (enc (inc_head D ++ [7; 0])) with (enc (inc_head D) ++ repeat Tp 6 ++ [T1; T0])
    by (rewrite !enc_app; cbn [enc dt repeat app]; reflexivity).
  apply evstep_refl.
Qed.
Lemma frzt_g3 D b K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: b :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> [S0]^^3 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3 ++ [S b; 8; 0])) (tc t1 *> [S0]^^(6 * Lp p - 6) *> fbehindV p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
  change (tc t1 *> [S0]^^3 *> fzW p Y ([S0]^^(NV p + g) *> r))
    with ([S1;S0;S0] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (tc (vTl p) *> [S0]^^(NV p + g) *> r)).
  eapply evstep_trans; [apply st_merge1|].
  change (3 :: S (2 + b) :: stkL K3) with (3 :: stkL (S b :: K3)). rewrite stkL_stk.
  eapply evstep_trans; [apply (t1_frz_stack (1 :: rev (S b :: K3)) l (3 + n) r); discriminate|].
  replace (inc_head (1 :: rev (S b :: K3)) ++ [8; 0]) with (2 :: rev K3 ++ [S b; 8; 0])
    by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
  apply evstep_refl.
Qed.
Theorem vword_t1_g3_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 40 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 18 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 3) - 34 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^3 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehindV p g r).
Proof.
  intros Hh HE HS HR. destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (F1 : (4 <= fst (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  assert (F2 : (7 <= snd (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  destruct (dnt3 b K3 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K3 ++ [S b; 8; 0]) <= mf (length X)) by (unfold mf; nia).
  destruct (finish t1 [] (rev K3 ++ [S b; 8; 0]) (mf (length X)) (1 + length X) (or_intror eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frzt_g3 D' b K3 l (3 * j + n) r B6)|].
  replace (6 * Lp p - 6) with (cf + (6 * Lp p - 6 - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Lemma frzt_g1 D b K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: b :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3 ++ [b; 7; 0])) (tc t1 *> [S0]^^(6 * Lp p - 6) *> fbehindV p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  change (stkL (0 :: b :: K3)) with (2 :: stkL (b :: K3)).
  change (tc t1 *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r))
    with ([S1] *> [S0] *> [S1]^^7 *> rs (T1 :: Y) (tc (vTl p) *> [S0]^^(NV p + g) *> r)).
  rewrite stkL_stk.
  eapply evstep_trans; [apply (t1_frz_stack2 (1 :: rev (b :: K3)) l (3 + n) r); discriminate|].
  replace (inc_head (1 :: rev (b :: K3)) ++ [7; 0]) with (2 :: rev K3 ++ [b; 7; 0])
    by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
  apply evstep_refl.
Qed.
Theorem vword_t1_g1_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 44 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 18 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 1) - 34 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehindV p g r).
Proof.
  intros Hh HE HS HR. destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (F2 : (7 <= snd (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  destruct (dnt1 b K3 (length X) B1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K3 ++ [b; 7; 0]) <= mf (length X)) by (unfold mf; nia).
  destruct (finish t1 [] (rev K3 ++ [b; 7; 0]) (mf (length X)) (1 + length X) (or_intror eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frzt_g1 D' b K3 l (3 * j + n) r B6)|].
  replace (6 * Lp p - 6) with (cf + (6 * Lp p - 6 - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Theorem vword_t1_g1_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 40 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 14 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 1) - 34 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehindV p g r).
Proof.
  intros LX HE HS HR. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dnt1 b K3 (length X) B1 ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K3 ++ [b; 7; 0]) <= mf (length X)) by (unfold mf; nia).
  destruct (finish2c t1 (rev K3 ++ [b; 7; 0]) (mf (length X)) (length X) (or_intror eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), cf. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frzt_g1 D' b K3 l (3 * j + n) r B6)|].
  replace (6 * Lp p - 6) with (cf + (6 * Lp p - 6 - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
Lemma v3_stack l gg D L m r : l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^(6 * Lp p) *> fbehindV p g r).
Proof.
  intros Hl Hg HD. unfold fzW.
  eapply evstep_trans; [apply (fcontact l gg (base L m) (stk D) Y _ Hl Hg)|].
  eapply evstep_trans; [apply (Vlife_tok p Y Hp EY (l + gg + 4)); lia|].
  assert (HW : walk (dstkV p ++ (l + gg + 4) :: stk D) WdV = Some (enc (inc_head D ++ [l + gg + 2]) ++ wtlV p)).
  { rewrite walk_app, (walk_dstkV p Hp).
    assert (C : l + gg = 2 \/ l + gg = 3 \/ l + gg = 4) by lia.
    replace (l + gg + 4) with (l + gg + 4 + 0) by lia. replace (l + gg + 2) with (l + gg + 2 + 0) by lia.
    destruct C as [-> | [-> | ->]]; cbn [Nat.add walk Nat.leb nz andb]; unfold wstep; cbn [Nat.sub tl0 repeat app];
      (rewrite walk_stk by (try exact HD; reflexivity)); rewrite enc_app, <- app_assoc; reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ _ _ HW sPO_WdV)|].
  unfold cfgR, CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
Lemma frzV3_core B0 lo P0 gg : lo <= 2 -> 2 <= gg <= 3 -> Inv (B0 ++ [lo; 0]) -> potD 1 (B0 ++ [lo; 0]) <= P0 ->
  (12 <= fst (fin (B0 ++ [lo; 0%nat])))%Z ->
  exists j Dn, Inv Dn /\ (2 * fs Dn = snd (fin (B0 ++ [lo; 0%nat])) + 2 * Z.of_nat gg + 3)%Z /\ length Dn = length B0 + 1 /\
    potD 1 Dn <= mv3 (length B0) P0 /\
    forall l n r, cfgR l n (enc (2 :: B0)) (tc (tailOf lo) *> [S0]^^gg *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: Dn)) ([S0]^^(6 * Lp p) *> fbehindV p g r).
Proof.
  intros Hlo Hg HS1 HS2 HS3.
  destruct (preV_S B0 lo P0 Hlo HS1 HS2) as (j & l & K1c & B' & lo' & Ks & Hl & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  rewrite <- B2 in HS3.
  destruct (dn_v3 l gg K1c P0 Hl Hg B1 HS3 B4) as (I1 & I2 & I3).
  exists (1 + j), (rev K1c ++ [l + gg + 2]). split; [exact I1|]. split; [rewrite I2, B2; reflexivity|].
  split; [rewrite length_app, length_rev; cbn [length]; lia|]. split; [rewrite <- B3; exact I3|].
  intros l0 n r. eapply evstep_trans; [apply R1|].
  change (enc (2 :: B')) with (Tp :: T1 :: enc B').
  eapply evstep_trans; [apply progress_evstep, st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ B5)|].
  eapply evstep_trans; [apply B6|].
  rewrite stkL_stk.
  eapply evstep_trans; [apply (v3_stack l gg (1 :: rev K1c) l0 (3 + (3 * j + n)) r Hl Hg); discriminate|].
  cbn [inc_head app]. replace (3 * (1 + j) + n) with (3 + (3 * j + n)) by lia. apply evstep_refl.
Qed.
Theorem vword_V_g23_law_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof.
  intros Hg Hh HX HE HS HR. destruct (snoc_ex X HX) as (u & y & EX).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  assert (ED : [h] ++ dg X ++ [0] = ([h] ++ dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length ([h] ++ dg u ++ [phi_ y]) = 2 * length X).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (frzV3_core ([h] ++ dg u ++ [phi_ y]) (plo y) (length X) gg (plo_le y) Hg S1 S2
              ltac:(h01 h; lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] Dn (mv3 (2 * length X) (length X)) (length X) (or_introl eq_refl) eq_refl F1 F4
              ltac:(lia) LX ltac:(h01 h; lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p) with (c + (6 * Lp p - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
Theorem vword_V_g23_law_nil gg X : 2 <= gg <= 3 -> 2 <= length X -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^gg *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof.
  intros Hg LX HE HS HR. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (snoc_ex X HX) as (u & y & EX).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length (dg u ++ [phi_ y]) = 2 * length X - 1).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (frzV3_core (dg u ++ [phi_ y]) (plo y) (length X) gg (plo_le y) Hg S1 S2 ltac:(lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c tE Dn (mv3 (2 * S (length X') - 1) (S (length X'))) (length X') (or_introl eq_refl) F1 F4
              ltac:(lia) ltac:(lia) ltac:(lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [lia|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; h01 h; lia|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p) with (c + (6 * Lp p - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End VCell.
Section VCell2.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = XV p' (2 * Lp p' - 2).
Variable g : nat.
Lemma frz2_core B P0 : Inv (B ++ [0]) -> potD 1 (B ++ [0]) <= P0 -> 1 <= length B ->
  (4 <= fst (fin (B ++ [0%nat])))%Z -> (1 <= snd (fin (B ++ [0%nat])))%Z ->
  exists j K3, Inv (rev K3) /\ (fs (rev K3) = 4 * fst (fin (B ++ [0%nat])) - 3)%Z /\ length K3 = length B + 3 /\
    potD 1 (rev K3) <= mk2 (length B) P0 /\
    forall l n r, cfgR l n (enc (2 :: B ++ [0])) (tc t1 *> [S0]^^2 *> fzW2 p' Y ([S0]^^(NV2 p' + g) *> r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehindV p' g r).
Proof.
  intros HS1 HS2 LB HS3 HS4.
  destruct (preP_core B P0 t1 HS1 HS2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in HS3, HS4.
  destruct K2 as [|b K3]; [cbn [length] in B3; lia|]. cbn [length] in B3.
  destruct (dn_k12 b K3 P0 B1 HS3 HS4 B4) as (I1 & I2 & I3).
  set (m1 := 2 * (length K3 + 1) * (P0 + 1) + 2 * length K3 * P0 + 4 * (length K3 + 5)) in *.
  destruct (preP2 (rev K3 ++ [S b; 1; 0; 0]) m1 t1 I1 I3) as (j3 & K4 & D3 & E1 & E2 & E3 & E4 & E5 & R3).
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
  eapply evstep_trans; [apply progress_evstep; exact (lin3e126_frz2.frz2_contact Y D' b K3 l0 (3 * j + n) _ B6)|].
  eapply evstep_trans; [apply R3|].
  eapply evstep_trans; [apply progress_evstep; exact (wake_touchV p' Y Hp EY g D3 K4 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j + n)))) by lia.
  apply evstep_refl.
Qed.
Theorem vword_t1_g2_law_hd h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * (Eh [h] X - 2) + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> fzW2 p' Y ([S0]^^(NV2 p' + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehindV p' g r).
Proof.
  intros Hh HX HE HS HR. set (M := mk2 (2 * length X + 1) (length X)) in *. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  rewrite app_assoc in S1, S2, S3, S4.
  assert (LB : length ([h] ++ dg X) = 2 * length X + 1) by (rewrite length_app, dg_len; cbn [length]; lia).
  destruct (frz2_core ([h] ++ dg X) (length X) S1 S2 ltac:(lia) ltac:(h01 h; lia) ltac:(h01 h; lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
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
Lemma frz0_core B P0 : Inv (B ++ [0]) -> potD 1 (B ++ [0]) <= P0 -> 1 <= length B ->
  (0 <= fst (fin (B ++ [0%nat])))%Z -> (0 <= snd (fin (B ++ [0%nat])))%Z ->
  exists j K3, Inv (rev K3) /\ (fs (rev K3) = 4 * fst (fin (B ++ [0%nat])) + 1)%Z /\ length K3 = length B + 3 /\
    potD 1 (rev K3) <= mk2 (length B) P0 /\
    forall l n r, cfgR l n (enc (2 :: B ++ [0])) (tc t1 *> fzW2 p' Y ([S0]^^(NV2 p' + g) *> r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehindV p' g r).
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
  eapply evstep_trans; [apply progress_evstep; exact (wake_touchV p' Y Hp EY g D3 K4 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j + n)))) by lia.
  apply evstep_refl.
Qed.
Theorem vword_t1_g0_law_hd h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * Eh [h] X + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> fzW2 p' Y ([S0]^^(NV2 p' + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehindV p' g r).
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
End VCell2.
