From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_wakef lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_frz.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e138_life1 lin3e693_walk.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Section TailOne.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Lemma touch3 D b K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: b :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S0]^^3 *> fzB p ([S1] *> [S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3 ++ [S b; 1; 1])) ([S0]^^(6 * Lp p) *> fbehind1 p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
  change (tc tE *> [S0]^^3 *> fzB p ([S1] *> [S0]^^(N + g) *> r)) with ([S0; S0] *> [S0] *> [S1]^^7 *> rs (T1 :: fzr p) ([S1] *> [S0]^^(N + g) *> r)).
  eapply evstep_trans; [apply st_merge_end|].
  change (3 :: S (2 + b) :: stkL K3) with (stkL (1 :: S b :: K3)). rewrite stkL_stk.
  eapply evstep_trans; [apply (wake_last p N g 1 (1 :: rev (1 :: S b :: K3)) l (3 + n) r Hp HN ltac:(lia)); discriminate|].
  replace (inc_head ((1 :: rev (1 :: S b :: K3)) ++ [1])) with (2 :: rev K3 ++ [S b; 1; 1])
    by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
  apply evstep_refl.
Qed.
Theorem wake3 h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 10 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 3) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^3 *> fzB p ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind1 p g r).
Proof.
  intros Hh HE HS HR. destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) tE S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (F1 : (4 <= fst (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  assert (F2 : (0 <= snd (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  destruct (dn_f3 p Hp N HN b K3 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K3 ++ [S b; 1; 1]) <= mf (length X)) by (unfold mf; nia).
  destruct (finish tE [] (rev K3 ++ [S b; 1; 1]) (mf (length X)) (1 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), cf. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (touch3 D' b K3 l (3 * j + n) r B6)|].
  replace (6 * Lp p) with (cf + (6 * Lp p - cf)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) _).
Qed.
End TailOne.
