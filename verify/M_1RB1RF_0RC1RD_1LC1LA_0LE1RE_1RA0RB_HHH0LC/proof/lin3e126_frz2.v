From L3 Require Import c0_to_c0_closure e12_to_e17_bval e51_to_e111_item e51_to_e93_frz e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e15_psi lin3e82_word lin3e93_hd0.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e90_dig lin3e90_inv
 lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz.
From Coq Require Import List Arith NArith ZArith Bool.
Import lin3e107_frzv.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma c_k12 : forall l r, l <* <[S1;S1;S0] {{B}}> [S1;S1;S0;S1;S1;S1;S1;S1;S1] *> r -[tm]->* l {{C}}> [S1;S0;S0;S1;S1;S1;S0;S0;S1;S1;S1;S1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma k12_contact l K r : CBr l (2 :: K) [] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> r) -[tm]->* CHr l K [T1; Tp; T1] ([S1] *> r).
Proof. unfold CBr, CHr. cbn [ls rs rc lpow Str_app app]. exact (c_k12 (ls l K) r). Qed.
Lemma dn_k12 b K3 P : AK (0 :: b :: K3) -> (4 <= fst (st (0%nat :: b :: K3)))%Z -> (1 <= snd (st (0%nat :: b :: K3)))%Z ->
  potD 1 (rev (0 :: b :: K3)) <= P ->
  Inv ((rev K3 ++ [S b; 1; 0; 0]) ++ [2]) /\
  fin ((rev K3 ++ [S b; 1; 0; 0]) ++ [2%nat]) = (8 * snd (st (0%nat :: b :: K3)) + 12, 8 * fst (st (0%nat :: b :: K3)) - 5)%Z /\
  potD 1 ((rev K3 ++ [S b; 1; 0; 0]) ++ [2]) <= 2 * (length K3 + 1) * (P + 1) + 2 * length K3 * P + 4 * (length K3 + 5).
Proof.
  cbn [AK st]. intros (_ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2 HP.
  pose proof (hf_spec b). pose proof (hf_spec (S b)).
  assert (HJ : J K3 [S b; 1; 0; 0; 2]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step. change (hf 2) with 1%Z. change (hf 1) with 0%Z. change (hf 0) with 0%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. rewrite <- app_assoc. cbn [app]. split; [exact I1|]. split.
  - rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. f_equal; lia.
  - replace (rev K3 ++ [S b; 1; 0; 0; 2]) with (rev (2 :: 0 :: 0 :: 1 :: S b :: K3)) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length Nat.sub] in *.
    pose proof (potK_exs K3 false) as Q1. pose proof (exs_potK K3 true) as Q2. pose proof (potK_exs K3 true) as Q1'. pose proof (exs_potK K3 false) as Q2'.
    assert (Q3 : 2 * length K3 * exs K3 <= 2 * length K3 * P) by (apply Nat.mul_le_mono_l; lia).
    assert (Q4 : 2 * S (length K3) * (b - 0) <= 2 * (length K3 + 1) * (P + 1)) by (apply Nat.mul_le_mono; lia).
    lia.
Qed.
Definition mk2 (n0 q : nat) : nat := 2 * (n0 + 4) * (2 * (n0 + 1) * (q + 1) + 2 * n0 * q + 4 * (n0 + 5) + 1).
Section Contact.
Variable Y : list rt.
Lemma k12_stack D l m r : D <> [] ->
  CBr (base l m) (3 :: stk D) [] ([S1] *> fzV Y r) -[tm]->* cfgR l m (enc (inc_head D ++ [1; 0; 0; 2])) (tc t1 *> rs (T1 :: Y) r).
Proof.
  intro HD. unfold fzV.
  change ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r) with (rs [T0; T0] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> rs (T1 :: Y) r)).
  eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|].
  eapply evstep_trans; [apply k12_contact|].
  assert (HW : walk (2 :: 3 :: stk D) [T1; Tp; T1] = Some (enc (inc_head D) ++ [T1; T0; T0; Tp; T1])).
  { cbn [walk Nat.leb nz andb wstep Nat.sub repeat app tl0]. rewrite walk_stk by (try reflexivity; exact HD). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_introl eq_refl)))|].
  replace (enc (inc_head D ++ [1; 0; 0; 2])) with (enc (inc_head D) ++ [T1; T0; T0; Tp; T1])
    by (rewrite !enc_app; cbn [enc dt repeat app]; reflexivity).
  apply evstep_refl.
Qed.
Lemma frz2_contact D b K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: b :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> [S0]^^2 *> fzV Y r) -[tm]->+
  cfgR l (3 + n) (enc (2 :: (rev K3 ++ [S b; 1; 0; 0]) ++ [2])) (tc t1 *> rs (T1 :: Y) r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
  change (tc t1 *> [S0]^^2 *> fzV Y r) with ([S1;S0;S0] *> fzV Y r).
  eapply evstep_trans; [apply st_merge1|].
  change (3 :: S (2 + b) :: stkL K3) with (3 :: stkL (S b :: K3)). rewrite stkL_stk.
  eapply evstep_trans; [apply (k12_stack (1 :: rev (S b :: K3)) l (3 + n) r); discriminate|].
  replace (inc_head (1 :: rev (S b :: K3)) ++ [1; 0; 0; 2]) with (2 :: (rev K3 ++ [S b; 1; 0; 0]) ++ [2])
    by (cbn [inc_head app rev]; rewrite <- !app_assoc; reflexivity).
  apply evstep_refl.
Qed.
End Contact.
(* the cell on K1 in front of a frozen word that wakes: any first blank N - 3, any far part Far and wake result Beh (WT: the wake); the laws for the single words are instances *)
Section CellN.
Variables (N : nat) (Y : list rt).
Variables Far Beh : side -> side.
Hypothesis WT : forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(N - 3) *> Beh r).
Lemma frz2_coreN B P0 : Inv (B ++ [0]) -> potD 1 (B ++ [0]) <= P0 -> 1 <= length B ->
  (4 <= fst (fin (B ++ [0%nat])))%Z -> (1 <= snd (fin (B ++ [0%nat])))%Z ->
  exists j K3, Inv (rev K3) /\ (fs (rev K3) = 4 * fst (fin (B ++ [0%nat])) - 3)%Z /\ length K3 = length B + 3 /\
    potD 1 (rev K3) <= mk2 (length B) P0 /\
    forall l n r, cfgR l n (enc (2 :: B ++ [0])) (tc t1 *> [S0]^^2 *> fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(N - 3) *> Beh r).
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
    assert (2 * (length B - 1 + 1) * (P0 + 1) <= 2 * (length B + 1) * (P0 + 1)) by (apply Nat.mul_le_mono_r; (clear - B3;lia)).
    assert (2 * (length B - 1) * P0 <= 2 * length B * P0) by (apply Nat.mul_le_mono_r; lia). lia. }
  intros l0 n r.
  eapply evstep_trans; [apply R1|].
  eapply evstep_trans; [apply progress_evstep; exact (frz2_contact Y D' b K3 l0 (3 * j + n) _ B6)|].
  eapply evstep_trans; [apply R3|].
  eapply evstep_trans; [apply progress_evstep; exact (WT D3 K4 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j + n)))) by lia.
  apply evstep_refl.
Qed.
Theorem frozen_t1_g2_law_hdN h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= N ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * (Eh [h] X - 2) + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(N - 3 - c) *> Beh r).
Proof.
  intros Hh HX HE HS HR. set (M := mk2 (2 * length X + 1) (length X)) in *. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  rewrite app_assoc in S1, S2, S3, S4.
  assert (LB : length ([h] ++ dg X) = 2 * length X + 1) by (rewrite length_app, dg_len; cbn [length]; lia).
  destruct (frz2_coreN ([h] ++ dg X) (length X) S1 S2 ltac:(lia) ltac:(h01 h; lia) ltac:(h01 h; lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4. cbn [app] in S3, S4, F2.
  destruct (finish2c tE (rev K3) M (S (length X)) (or_introl eq_refl) F1 F4
              ltac:(rewrite length_rev; (clear - F3;lia)) ltac:(clear;lia) ltac:(h01 h; (clear - F2 HS M S3;lia))) as (h' & Z & k & c & Hh' & A1 & A2 & A3 & A4 & A5 & R).
  exists h', Z, (k + j), c. split; [exact Hh'|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; rewrite ?p4S in A4; h01 h; h01 h'; (clear - A4 F2 S3;lia)|]. split; [lia|].
  intros l0 n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])).
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N - 3) with (c + (N - 3 - c)) at 1 by (clear - A3 A5 F4 HR LB M;lia). rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
Theorem frozen_t1_g2_law_nilN X : 1 <= length X -> (8 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X) (length X)) + 1) + 12 * Z.of_nat (length X) + 18 <= 4 * Ew X)%Z ->
  4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 15 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [] Z + Z.of_nat c = 4 * (Eh [] X - 2) + 2)%Z /\ c <= 4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^2 *> fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - 3 - c) *> Beh r).
Proof.
  intros LX HE HS HR. set (M := mk2 (2 * length X) (length X)) in *. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LB : length (dg X) = 2 * length X) by apply dg_len.
  destruct (frz2_coreN (dg X) (length X) S1 S2 ltac:(lia) ltac:(lia) ltac:(lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] (rev K3) M (S (length X)) (or_introl eq_refl) eq_refl F1 F4
              ltac:(rewrite length_rev; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; lia|]. split; [lia|].
  intros l0 n r. change (regP [] X) with (enc (2 :: dg X ++ [0])).
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N - 3) with (c + (N - 3 - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by (clear;lia). apply (R l0 (3 * j + n) _).
Qed.
End CellN.
Section Frz2.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Theorem frozen_t1_g2_law_hd h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * (Eh [h] X - 2) + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> fzV Y ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind p' g r).
Proof.
 exact (frozen_t1_g2_law_hdN (6 * Lp p') Y (fun r => [S0]^^(N + g) *> r) (fun r => fbehind p' g r) (wake_touch p' Y Hp EY N g HN) h X).
Qed.
Theorem frozen_t1_g2_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X) (length X)) + 1) + 12 * Z.of_nat (length X) + 18 <= 4 * Ew X)%Z ->
  4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 15 <= 6 * Lp p' ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [] Z + Z.of_nat c = 4 * (Eh [] X - 2) + 2)%Z /\ c <= 4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^2 *> fzV Y ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind p' g r).
Proof.
 exact (frozen_t1_g2_law_nilN (6 * Lp p') Y (fun r => [S0]^^(N + g) *> r) (fun r => fbehind p' g r) (wake_touch p' Y Hp EY N g HN) X).
Qed.
End Frz2.
