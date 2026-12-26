From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_sweep lin3e107_frzv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e126_frz2 lin3e126_foldz lin3e133_frzb lin3e98_frz0 lin3w58_desc.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Section CellT.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Variables Far Beh : side -> side.
Hypothesis WT : forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> Beh r).
Lemma frz2_coreT B P0 : Inv (B ++ [0]) -> potD 1 (B ++ [0]) <= P0 -> 1 <= length B ->
  (4 <= fst (fin (B ++ [0%nat])))%Z -> (1 <= snd (fin (B ++ [0%nat])))%Z ->
  exists j K3, Inv (rev K3) /\ (fs (rev K3) = 4 * fst (fin (B ++ [0%nat])) - 3)%Z /\ length K3 = length B + 3 /\
    potD 1 (rev K3) <= mk2 (length B) P0 /\
    forall l n r, cfgR l n (enc (2 :: B ++ [0])) (tc t1 *> [S0]^^2 *> fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> Beh r).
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
  eapply evstep_trans; [apply progress_evstep; exact (frz2_contact Y D' b K3 l0 (3 * j + n) _ B6)|].
  eapply evstep_trans; [apply R3|].
  eapply evstep_trans; [apply progress_evstep; exact (WT D3 K4 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j + n)))) by lia.
  apply evstep_refl.
Qed.
Theorem frozen_t1_g2_law_hdT h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * (Eh [h] X - 2) + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> Beh r).
Proof.
  intros Hh HX HE HS HR. set (M := mk2 (2 * length X + 1) (length X)) in *. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  rewrite app_assoc in S1, S2, S3, S4.
  assert (LB : length ([h] ++ dg X) = 2 * length X + 1) by (rewrite length_app, dg_len; cbn [length]; lia).
  destruct (frz2_coreT ([h] ++ dg X) (length X) S1 S2 ltac:(lia) ltac:(h01 h; lia) ltac:(h01 h; lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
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
Theorem frozen_t1_g2_law_nilT X : 1 <= length X -> (8 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X) (length X)) + 1) + 12 * Z.of_nat (length X) + 18 <= 4 * Ew X)%Z ->
  4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 15 <= 6 * Lp p' ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [] Z + Z.of_nat c = 4 * (Eh [] X - 2) + 2)%Z /\ c <= 4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^2 *> fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> Beh r).
Proof.
  intros LX HE HS HR. set (M := mk2 (2 * length X) (length X)) in *. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LB : length (dg X) = 2 * length X) by apply dg_len.
  destruct (frz2_coreT (dg X) (length X) S1 S2 ltac:(lia) ltac:(lia) ltac:(lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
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
Lemma frz0_coreT B P0 : Inv (B ++ [0]) -> potD 1 (B ++ [0]) <= P0 -> 1 <= length B ->
  (0 <= fst (fin (B ++ [0%nat])))%Z -> (0 <= snd (fin (B ++ [0%nat])))%Z ->
  exists j K3, Inv (rev K3) /\ (fs (rev K3) = 4 * fst (fin (B ++ [0%nat])) + 1)%Z /\ length K3 = length B + 3 /\
    potD 1 (rev K3) <= mk2 (length B) P0 /\
    forall l n r, cfgR l n (enc (2 :: B ++ [0])) (tc t1 *> lin3e107_frzv.fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> Beh r).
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
  eapply evstep_trans; [apply progress_evstep; exact (WT D3 K4 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j + n)))) by lia.
  apply evstep_refl.
Qed.
Theorem frozen_t1_g0_law_hdT h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * Eh [h] X + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> lin3e107_frzv.fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> Beh r).
Proof.
  intros Hh HX HE HS HR. set (M := mk2 (2 * length X + 1) (length X)) in *. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  rewrite app_assoc in S1, S2, S3, S4.
  assert (LB : length ([h] ++ dg X) = 2 * length X + 1) by (rewrite length_app, dg_len; cbn [length]; lia).
  destruct (frz0_coreT ([h] ++ dg X) (length X) S1 S2 ltac:(lia) ltac:(h01 h; lia) ltac:(h01 h; lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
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
Theorem frozen_t1_g0_law_nilT X : 1 <= length X -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X) (length X)) + 1) + 12 * Z.of_nat (length X) + 18 <= 4 * Ew X)%Z ->
  4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 15 <= 6 * Lp p' ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [] Z + Z.of_nat c = 4 * Eh [] X + 2)%Z /\ c <= 4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> lin3e107_frzv.fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> Beh r).
Proof.
  intros LX HE HS HR. set (M := mk2 (2 * length X) (length X)) in *. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LB : length (dg X) = 2 * length X) by apply dg_len.
  destruct (frz0_coreT (dg X) (length X) S1 S2 ltac:(lia) ltac:(lia) ltac:(lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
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
End CellT.
Definition tfarL (p g1 P1 g : nat) : list sym := fzBL p g1 ++ fzBL P1 (Nfz P1 + g).
Lemma tfar_L p g1 P1 g r : fzB p ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) = tfarL p g1 P1 g *> r.
Proof. unfold tfarL. rewrite Str_app_assoc, <- (fzB_L P1), <- fzB_L. reflexivity. Qed.
Definition tbehL (q P1 e g : nat) : list sym := mk6 ++ [S0]^^(3 * e + 20) ++ fzBL q (Z.to_nat (gapYn q P1 e)) ++ fbL P1 g.
Lemma tbeh_L q P1 e g r : tbeh q P1 e g r = tbehL q P1 e g *> r.
Proof. unfold tbehL, tbeh. rewrite !Str_app_assoc, <- fbehind_L, <- fzB_L. reflexivity. Qed.
Definition vwakeT (s : sst) (p : nat) : option sst :=
  match s with (K1, Hd, q, Iv) => if Nat.even (bres Iv) then frz2F Hd q Iv (p - 1) else None | _ => None end.
Theorem vwakeT_ok s p e g1 g s1 : 4 <= p -> vwakeT s p = Some s1 -> bandE (p - 2) e ->
  (N.of_nat g1 + 8 * LpN (p - 2) = N.of_nat e + bneedG p)%N ->
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^g1 *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r))) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> tbeh (p - 2) (p + 1) e g r) /\
  n' + clS s1 W' + N.to_nat G' + length (tbehL (p - 2) (p + 1) e g) = n + clS s W + N.to_nat G + length (tfarL p g1 (p + 1) g).
Proof.
  intros Hp4 HV HE Eg W G HR. destruct s as [[[k Hd] q] Iv]. unfold vwakeT in HV. destruct k; try discriminate HV.
  destruct (Nat.even (bres Iv)) eqn:CE; [|discriminate].
  assert (BL : bres Iv < 4) by (unfold bres; lia).
  assert (B02 : bres Iv = 0 \/ bres Iv = 2).
  { destruct (bres Iv) as [|[|[|[|b]]]]; [left; reflexivity|discriminate CE|right; reflexivity|discriminate CE|lia]. }
  clear CE BL. pose proof HR as (Hne & LW & HH & HX). cbn [cfgS clS kT isV] in *. unfold frz2F in HV.
  destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  assert (HN : N.to_nat (bneedG p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9).
  { pose proof (fzcl_eq p) as EC. rewrite EF in EC. cbn [rl rtl] in EC.
    pose proof (clO_le (p - 1) (2 * Lp (p - 1) - 2)) as BD. unfold clO in BD. rewrite <- EY in BD. cbn [rl rtl] in BD.
    pose proof (Lp_ge (p - 1)). unfold bneedG. rewrite lin3e0_fastphi.LpF_eq, LpN_eq. cbn [rl rtl]. lia. }
  assert (E1 : S (p - 2) = p - 1) by lia.
  assert (ELp : Lp (p - 1) = 4 * Lp (p - 2) + 1) by (rewrite <- E1; reflexivity).
  rewrite LpN_eq in Eg.
  assert (WT : forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
     cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r))) -[tm]->+
     cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp (p - 1) - 3) *> tbeh (p - 2) (p + 1) e g r)).
  { intros D K3 l n r HS. rewrite <- E1. apply (wake_touchT (p - 2) (p + 1) Y ltac:(lia) ltac:(lia)); [rewrite E1; exact EY|exact HE| |exact HS].
    rewrite E1. lia. }
  assert (ER : Z.of_N (6 * LpN (p - 1)) = Z.of_nat (6 * Lp (p - 1))) by (rewrite LpN_eq; lia).
  assert (EZ : forall x, fzB p x = fzV Y x) by (intro x; unfold fzB, fzV; rewrite EF; reflexivity).
  assert (Hp' : 2 <= p - 1) by lia. pose proof (Lp_pos (p - 1)) as HLp.
  set (Far := fun r : side => [S0]^^g1 *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r)) in *.
  set (Beh := fun r : side => tbeh (p - 2) (p + 1) e g r) in *.
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
  - destruct B02 as [CO|CO].
  + dif HV C. bools. apply Some_inj in HV.
    replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g0_law_nilT (p - 1) Y Hp' Far Beh WT X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    assert (ES : s1 = (KE, [], S q, 4 * Iv + 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z) by (subst s1; repeat f_equal; lia).
    rewrite ES.
    apply (fin_stepC K1 [] Iv W G KE [] (S q) (4 * Iv + 2)%Z (6 * Lp (p - 1) - 3) (4 * (mk2 (2 * q) q + 1) + 12 * q + 12) X
             (fun r => fzB p (Far r)) Beh _ _ (tfar_L p g1 (p + 1) g) (tbeh_L (p - 2) (p + 1) e g)).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
  + dif HV C. bools. apply Some_inj in HV.
    replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g2_law_nilT (p - 1) Y Hp' Far Beh WT X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    assert (ES : s1 = (KE, [], S q, 4 * Iv + 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z) by (subst s1; repeat f_equal; lia).
    rewrite ES.
    apply (fin_stepC K1 [] Iv W G KE [] (S q) (4 * Iv + 2)%Z (6 * Lp (p - 1) - 3) (4 * (mk2 (2 * q) q + 1) + 12 * q + 12) X
             (fun r => fzB p (Far r)) Beh _ _ (tfar_L p g1 (p + 1) g) (tbeh_L (p - 2) (p + 1) e g)).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
  - destruct B02 as [CO|CO].
  + dif HV C. bools.
    replace (2 * Z.of_nat q + 1)%Z with (Z.of_nat (2 * q + 1)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g0_law_hdT (p - 1) Y Hp' Far Beh WT hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], S q, 4 * Iv + 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z).
    { dif HV C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
      - dif HV C3. bools. apply Some_inj in HV. subst s1. rewrite D1 by lia. repeat f_equal. lia. }
    rewrite ES.
    apply (fin_stepC K1 [hd] Iv W G KE [h'] (S q) (4 * Iv + 2)%Z (6 * Lp (p - 1) - 3) (4 * (mk2 (2 * q + 1) q + 1) + 32 * q + 40) X
             (fun r => fzB p (Far r)) Beh _ _ (tfar_L p g1 (p + 1) g) (tbeh_L (p - 2) (p + 1) e g)).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
  + dif HV C. bools.
    replace (2 * Z.of_nat q + 1)%Z with (Z.of_nat (2 * q + 1)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g2_law_hdT (p - 1) Y Hp' Far Beh WT hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], S q, 4 * Iv + 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z).
    { dif HV C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
      - dif HV C3. bools. apply Some_inj in HV. subst s1. rewrite D1 by lia. repeat f_equal. lia. }
    rewrite ES.
    apply (fin_stepC K1 [hd] Iv W G KE [h'] (S q) (4 * Iv + 2)%Z (6 * Lp (p - 1) - 3) (4 * (mk2 (2 * q + 1) q + 1) + 32 * q + 40) X
             (fun r => fzB p (Far r)) Beh _ _ (tfar_L p g1 (p + 1) g) (tbeh_L (p - 2) (p + 1) e g)).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
Qed.
