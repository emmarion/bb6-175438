From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d18_late.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wake lin3e51_wakef lin3e54_wake0 lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fbehind0 (p g : nat) (r : side) : side := trainR (dts p) (Db *> [S0]^^g *> r).
Definition Nfz (p : nat) : nat := 8 * Lp p + 4 * p + 12 - rl (Tp :: T1 :: fzr p).
Lemma frz_room0 p : Nfz p + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Proof.
  unfold Nfz. pose proof (clO_le p (2 * Lp p - 1)) as HC. unfold clO in HC. rewrite <- fzr_eq in HC.
  pose proof (lin3d18_late.Lp_ge p) as HL. lia.
Qed.
Section Frz0.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Lemma frz_g0 D K l n r : sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> fzB p ([S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^(6 * Lp p) *> fbehind0 p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|]. rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walk0 p (fzr p) Hp (fzr_eq p) N g HN (1 :: rev K) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
Lemma dn_f0 K2 P : AK (0 :: K2) -> (0 <= fst (st (0%nat :: K2)))%Z -> potD 1 (rev (0 :: K2)) <= P ->
  Inv (rev (0 :: K2) ++ [0]) /\ fs (rev (0 :: K2) ++ [0]) = (2 * snd (st (0%nat :: K2)))%Z /\
  potD 1 (rev (0 :: K2) ++ [0]) <= 2 * length K2 * P.
Proof.
  intros HA H1 HP.
  assert (HJ : J (0 :: K2) [0]) by (split; [exact HA|cbn [AD]; change (hf 0) with 0%Z; split; [exact H1|exact I]]).
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2. destruct (st (0 :: K2)) as [s t]. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - change (rev (0 :: K2) ++ [0]) with (rev (0 :: 0 :: K2)). rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length] in *.
    pose proof (potK_exs K2 true) as Q1. pose proof (exs_potK K2 false) as Q2.
    assert (Q3 : 2 * length K2 * exs K2 <= 2 * length K2 * P) by (apply Nat.mul_le_mono_l; lia).
    lia.
Qed.
Definition mf0 (q : nat) : nat := 2 * (2 * q + 1) * q.
Theorem frozen_tE_g0_law_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf0 (length X)) + 1) + 12 * Z.of_nat (length X) + 16 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf0 (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * Eh [h] X - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf0 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> fzB p ([S0]^^(N + g) *> r)) -[tm]->+
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind0 p g r).
Proof.
  intros Hh HE HS HR. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  assert (F1 : (0 <= fst (st (0%nat :: K2)))%Z) by (h01 h; lia).
  destruct (dn_f0 K2 (length X) B1 F1 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (0 :: K2) ++ [0]) <= mf0 (length X)) by (unfold mf0; rewrite LK in I3; nia).
  destruct (finish tE [] (rev (0 :: K2) ++ [0]) (mf0 (length X)) (1 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_progress_trans; [apply R1|].
  eapply progress_evstep_trans; [exact (frz_g0 D' (0 :: K2) l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
End Frz0.
