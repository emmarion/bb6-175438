(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c0_to_c0_closure e12_to_e17_bval e17_to_e19_step e48_to_e88_norm e50_to_e87_run e51_to_e111_item e51_to_e93_frz e54_to_e121_law
 e54_to_zg_touch e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res r13_to_r13_tlaw.
From L3 Require lin3e126_frz2.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e98_wake.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_val lin3e17_any lin3e48_abse lin3e82_word
 lin3e50_sweep lin3e50_vmap lin3e51_wakef lin3e98_frz0 lin3e98_train.
Local Open Scope Z_scope.
Definition Iwk (h q p : nat) (E : Z) : Z := 8 * (1 + Z.of_nat h) * 4 ^ Z.of_nat q - 2 * 4 ^ Z.of_nat (S p) - 2 - 2 * E.
Definition wakeV (h q p : nat) (E : Z) : Z := 16 * absI (Iwk h q p E) (dtsN p) + 16.
Lemma six_Lp p : 6 * Z.of_nat (Lp p) = 2 * 4 ^ Z.of_nat (S p) - 2.
Proof. pose proof (lin3r13_tlaw.LpN_Z p) as H. rewrite LpN_eq, nat_N_Z in H. lia. Qed.
Theorem wake_law h w G p (g : nat) : (h <= 1)%nat -> w <> [] -> (1 <= p)%nat -> (G mod 4 = 0)%N ->
  let q := length w in let E := Ew w - Z.of_N G in
  0 <= E ->
  2 * E + 4 * (Z.of_nat (mf0 q) + 1) + 12 * Z.of_nat q + 16 <= 8 * 4 ^ Z.of_nat q * (Z.of_nat h + 1) ->
  (4 * (mf0 q + 1) + 12 * q + 12 <= 6 * Lp p)%nat ->
  4 ^ Z.of_nat p + 12 * Z.of_nat (q + p + 3) <= Iwk h q p E ->
  (12 * (q + p + 3) <= g)%nat ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (q + p + 3)%nat /\ Ew Z + Z.of_nat ck = wakeV h q p E /\
    (ck <= 12 * (q + p + 3))%nat /\ (exists m, ck = 4 * m)%nat /\
    forall l n rr, cfgR l n (regP [h] w) (tc tE *> [S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p + g) *> rr)) -[tm]->+
                   cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros Hh Hne Hp HG q E HE HS HR HI Hg.
  assert (HU : Forall (fun x => (x <= 1)%nat) [h]) by (constructor; [exact Hh|constructor]).
  destruct (jumpE [h] HU tE (or_introl eq_refl) w G Hne ltac:(rewrite HG; fold E; lia)) as (X & j0 & LX & EX & _ & R0).
  rewrite HG in EX, R0. replace (Ew w - Z.of_N G + Z.of_N 0) with E in EX by (unfold E; lia).
  destruct (frozen_tE_g0_law_hd p Hp (Nfz p) g (frz_room0 p) h X Hh ltac:(lia) ltac:(rewrite LX, EX; exact HS) ltac:(rewrite LX; exact HR))
    as (Z1 & k1 & c1 & A1 & A2 & A3 & A4 & A5 & R1).
  rewrite LX in A3, A4, A5. fold q in A3, A4, A5.
  unfold Eh, hv in A4. rewrite A3, LX in A4. fold q in A4. rewrite !p4S in A4.
  destruct (Ew_mod4 Z1) as [mz EZ]. destruct (Ew_mod4 X) as [mx EmX].
  pose proof (six_Lp p) as E6. pose proof (p4pos q) as HQ. pose proof (p4pos p) as HPp. rewrite p4S in E6.
  set (G1 := N.of_nat (6 * Lp p - c1)).
  assert (HG1 : (G1 mod 4 = 2)%N).
  { assert (EG : G1 = (2 + N.of_nat (Z.to_nat ((6 * Z.of_nat (Lp p) - 2 - Z.of_nat c1) / 4)) * 4)%N).
    { assert (ED : 6 * Z.of_nat (Lp p) - 2 - Z.of_nat c1 = 4 * (2 * 4 ^ Z.of_nat p - 1 - (- 2 * mx + 2 * Z.of_nat h * 4 ^ Z.of_nat q - 1 + 2 * 4 ^ Z.of_nat q - mz))) by (clear - A4 E6 EZ EmX q;lia).
      rewrite ED, Z.mul_comm, Z.div_mul by (clear;lia). unfold G1. clear - A4 A5 ED EZ EmX HR q;lia. }
    rewrite EG, N.Div0.mod_add. reflexivity. }
  assert (EG1 : Z.of_N G1 = 6 * Z.of_nat (Lp p) - Z.of_nat c1) by (unfold G1; (clear - A4 A5 EZ EmX G1 HG1 HR q;lia)).
  assert (EI : Ew Z1 - Z.of_N G1 = Iwk h q p E) by (unfold Iwk; rewrite p4S; (clear - A4 E E6 EG1 EX EZ EmX G1 HG1 q;lia)).
  assert (HZ1 : Z1 <> []) by (intro E0; rewrite E0 in A3; cbn in A3; (clear - A3 A4 EG1 EZ EmX G1 HG1 q;lia)).
  destruct (dead_law [] Z1 G1 p g eq_refl HZ1 HG1 ltac:(rewrite EI, A3; replace (1 + q + p + 2)%nat with (q + p + 3)%nat by (clear - q;lia); exact HI)
              ltac:(rewrite A3; (clear - Hg q;lia))) as (Z & k & ck & B1 & B2 & B3 & B4 & B5 & B6 & R2).
  rewrite A3 in B3, B5. rewrite EI in B4.
  exists Z, (k + k1 + j0)%nat, ck. split; [exact B1|]. split; [exact B2|]. split; [(clear - A4 B3 EG1 EZ EmX G1 HG1 q;lia)|]. split; [exact B4|]. split; [(clear - B5 q;lia)|]. split; [exact B6|].
  intros l n rr. eapply evstep_progress_trans; [apply R0|]. change (N.to_nat 0) with 0%nat. cbn [lpow Str_app].
  eapply progress_evstep_trans; [apply R1|]. unfold fbehind0.
  replace (6 * Lp p - c1)%nat with (N.to_nat G1) by (unfold G1; (clear;lia)).
  replace (3 * (k + k1 + j0) + n)%nat with (3 * k + (3 * k1 + (3 * j0 + n)))%nat by (clear;lia). apply R2.
Qed.
Theorem wake_rden q hb w n G p g2 : okG w -> (1 <= idx w)%N -> length w = q -> (1 <= p)%nat -> (G mod 4 = 0)%N ->
  let E := Ew w - Z.of_N G in let h := hdd hb in
  0 <= E ->
  2 * E + 4 * (Z.of_nat (mf0 q) + 1) + 12 * Z.of_nat q + 16 <= 8 * 4 ^ Z.of_nat q * (Z.of_nat h + 1) ->
  (4 * (mf0 q + 1) + 12 * q + 12 <= 6 * Lp p)%nat ->
  4 ^ Z.of_nat p + 12 * Z.of_nat (q + p + 3) <= Iwk h q p E ->
  (N.of_nat (Nfz p + 12 * (q + p + 3)) <= g2)%N ->
  exists Z n' ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (q + p + 3)%nat /\ Ew Z + Z.of_N ck = wakeV h q p E /\
    (ck <= 12 * N.of_nat (q + p + 3))%N /\ (ck mod 4 = 0)%N /\
    vof (FE (q + p + 3) t1, idx Z, n') = VS 0 false (q + p + 3) 0 (wakeV h q p E - Z.of_N ck) (n' + cellsW Z) /\
    forall l rr, rden (FO q tE, stOf q hb (idx w), n) l ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> rr)) -[tm]->+
                 rden (FE (q + p + 3) t1, idx Z, n') l ([S0]^^(N.to_nat (g2 - N.of_nat (Nfz p) - ck)) *> rr).
Proof.
  intros Hok H1 HL Hp HG E h HE HS HR HI Hg2. subst E h.
  assert (Hne : w <> []).
  { intro E0. subst w. destruct (okG_blk [] Hok) as (_ & Hlt & _). cbn [length LpN] in Hlt. lia. }
  set (g := (N.to_nat g2 - Nfz p)%nat).
  pose proof (wake_law (hdd hb) w G p g ltac:(destruct hb; cbn; lia) Hne Hp HG) as WL. cbv zeta in WL. rewrite HL in WL.
  destruct (WL HE HS HR HI ltac:(unfold g; lia)) as (Z & k & ck & B1 & B2 & B3 & B4 & B5 & (m & B6) & R).
  exists Z, (N.of_nat (3 * k + N.to_nat n)), (N.of_nat ck).
  split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [rewrite nat_N_Z; exact B4|]. split; [lia|].
  split; [rewrite B6; replace (N.of_nat (4 * m)) with (N.of_nat m * 4)%N by lia; apply N.Div0.mod_mul|].
  split.
  { rewrite (vof_E (q + p + 3) t1 Z _ B1 B3). cbn [kindOf]. f_equal. rewrite Ew_Ev. rewrite nat_N_Z. lia. }
  intros l rr. unfold rden.
  destruct (reg_phi q hb w Hok HL H1) as [E1 _].
  change (fst (phiFN (FO q tE) (stOf q hb (idx w)))) with (fst (phiFN (FO q t1) (stOf q hb (idx w)))). rewrite E1.
  change (snd (phiFN (FO q tE) (stOf q hb (idx w)))) with tE.
  destruct (regE_phi (q + p + 3) Z B1 B3) as [E2 E3]. rewrite E2, E3.
  replace (N.to_nat g2) with (Nfz p + g)%nat by (unfold g; (clear - Hg2 Hp;lia)).
  replace (N.to_nat (g2 - N.of_nat (Nfz p) - N.of_nat ck)) with (g - ck)%nat by (unfold g; (clear;lia)).
  rewrite Nat2N.id. exact (R l (N.to_nat n) rr).
Qed.
End lin3e98_wake.

Module lin3e133_frzb.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec
 lin3c1_entry lin3e51_wakef lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz List Arith NArith ZArith Bool
 lin3e54_wake0 lin3e98_frz0 lin3e107_frzv lin3e126_frz2 lin3zg_touch ListNotations.
Local Open Scope nat_scope.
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
Proof. exact (touch0_nil _ _ _ (touch_wakes 0 _ _ _ _ ltac:(lia) (frozen_wakes p N g Hp HN)) X). Qed.
Theorem frozen_tE_g2_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 12 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 2) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^2 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof. exact (touchE_hd 2 _ _ _ ltac:(lia) (touch_wakes 2 _ _ _ _ ltac:(lia) (frozen_wakes p N g Hp HN)) h X). Qed.
Theorem frozen_tE_g2_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 8 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 2) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^2 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind p g r).
Proof. exact (touchE_nil 2 _ _ _ ltac:(lia) (touch_wakes 2 _ _ _ _ ltac:(lia) (frozen_wakes p N g Hp HN)) X). Qed.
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
(* residue 0: the cell on K1 in front of a frozen word that wakes: any first blank N - 3, any far part Far and wake result Beh (WT: the wake); the laws for the single words are instances *)
Section CellN.
Variables (N : nat) (Y : list rt).
Variables Far Beh : side -> side.
Hypothesis WT : forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(N - 3) *> Beh r).
Lemma frz0_coreN B P0 : Inv (B ++ [0]) -> potD 1 (B ++ [0]) <= P0 -> 1 <= length B ->
  (0 <= fst (fin (B ++ [0%nat])))%Z -> (0 <= snd (fin (B ++ [0%nat])))%Z ->
  exists j K3, Inv (rev K3) /\ (fs (rev K3) = 4 * fst (fin (B ++ [0%nat])) + 1)%Z /\ length K3 = length B + 3 /\
    potD 1 (rev K3) <= mk2 (length B) P0 /\
    forall l n r, cfgR l n (enc (2 :: B ++ [0])) (tc t1 *> lin3e107_frzv.fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(N - 3) *> Beh r).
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
Theorem frozen_t1_g0_law_hdN h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= N ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * Eh [h] X + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> lin3e107_frzv.fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(N - 3 - c) *> Beh r).
Proof.
  intros Hh HX HE HS HR. set (M := mk2 (2 * length X + 1) (length X)) in *. destruct (hd1_string h X Hh HE) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  rewrite app_assoc in S1, S2, S3, S4.
  assert (LB : length ([h] ++ dg X) = 2 * length X + 1) by (rewrite length_app, dg_len; cbn [length]; lia).
  destruct (frz0_coreN ([h] ++ dg X) (length X) S1 S2 ltac:(clear - LB S2;lia) ltac:(h01 h; (clear - HE HU S3;lia)) ltac:(h01 h; (clear - HE HU S4;lia))) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4. cbn [app] in S3, S4, F2.
  destruct (finish2c tE (rev K3) M (S (length X)) (or_introl eq_refl) F1 F4
              ltac:(rewrite length_rev; (clear - F3;lia)) ltac:(clear;lia) ltac:(h01 h; (clear - F2 HS M S3;lia))) as (h' & Z & k & c & Hh' & A1 & A2 & A3 & A4 & A5 & R).
  exists h', Z, (k + j), c. split; [exact Hh'|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; rewrite ?p4S in A4; h01 h; h01 h'; (clear - A4 F2 S3;lia)|]. split; [(clear - A5 M;lia)|].
  intros l0 n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])).
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N - 3) with (c + (N - 3 - c)) at 1 by (clear - A3 A5 F4 HR LB M;lia). rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
Theorem frozen_t1_g0_law_nilN X : 1 <= length X -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X) (length X)) + 1) + 12 * Z.of_nat (length X) + 18 <= 4 * Ew X)%Z ->
  4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 15 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [] Z + Z.of_nat c = 4 * Eh [] X + 2)%Z /\ c <= 4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> lin3e107_frzv.fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - 3 - c) *> Beh r).
Proof.
  intros LX HE HS HR. set (M := mk2 (2 * length X) (length X)) in *. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LB : length (dg X) = 2 * length X) by apply dg_len.
  destruct (frz0_coreN (dg X) (length X) S1 S2 ltac:(lia) ltac:(lia) ltac:(lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] (rev K3) M (S (length X)) (or_introl eq_refl) eq_refl F1 F4
              ltac:(rewrite length_rev; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; lia|]. split; [lia|].
  intros l0 n r. change (regP [] X) with (enc (2 :: dg X ++ [0])).
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N - 3) with (c + (N - 3 - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End CellN.
Section Frz0K.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Theorem frozen_t1_g0_law_hd h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * Eh [h] X + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> lin3e107_frzv.fzV Y ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind p' g r).
Proof.
 exact (frozen_t1_g0_law_hdN (6 * Lp p') Y (fun r => [S0]^^(N + g) *> r) (fun r => fbehind p' g r) (wake_touch p' Y Hp EY N g HN) h X).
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
End lin3e133_frzb.

Module lin3e240_wake.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e17_any lin3e51_wakef lin3e82_word lin3e93_frz lin3e98_frz0 lin3e133_frzb lin3e93_sweep.
Definition wakeCost q := 4*(mf q+1)+32*q+8.
Definition wakeF q I := (-2*I-4+4*p4 q)%Z.
Lemma wake_cases p N g X I :
 1<=p -> N+rl (Tp::T1::fzr p)=8*Lp p+4*p+12 ->
 let q:=length X in
 1<=q -> (8<=Ew X)%Z -> (Eh [] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (wakeCost q)+4<=8*p4 q)%Z ->
 wakeCost q<=6*Lp p -> (Z.of_nat (wakeCost q)<=wakeF q I)%Z ->
 exists Z k c, Z<>[] /\ length Z=q /\ hok [0%nat]=true /\
 (Eh [0%nat] Z+Z.of_nat c=wakeF q I)%Z /\ c<=wakeCost q /\
 forall l n r, cfgK KE [] X l n ([S0]^^(bres I) *> fzB p ([S0]^^(N+g) *> r)) -[tm]->*
 cfgK KE [0%nat] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehind p g r).
Proof.
 intros P E q Q H V U R B.
 unfold wakeCost,wakeF,q in *. rewrite p4_eq in U,B |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (frozen_tE_g0_law_nil p P N g E X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Y & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   intros. apply progress_evstep. apply Run.
 - destruct (frozen_tE_g1_law_nil p P N g E X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Y & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (frozen_tE_g2_law_nil p P N g E X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Y & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (frozen_tE_g3_law_nil p P N g E X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Y & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
Qed.
End lin3e240_wake.
