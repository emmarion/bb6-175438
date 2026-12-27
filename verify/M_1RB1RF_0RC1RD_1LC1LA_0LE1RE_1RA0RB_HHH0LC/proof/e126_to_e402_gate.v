(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb d28_to_d44_partial e12_to_e17_bval e48_to_e88_norm
 e51_to_e111_item e51_to_e93_frz e52_to_e53_q3 e54_to_e121_law e54_to_zg_touch e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res
 e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e126_dv.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e90_dig
 lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Definition Dv : list sym := [S1;S1;S1;S0;S1;S1;S1;S1;S1;S1].
Lemma c_k12dv : forall l r, l {{B}}> [S1; S1;S1;S1;S0;S1;S1;S1;S1;S1;S1; S0;S0;S0;S0] *> r -[tm]->*
                            l {{C}}> [S1;S0; S0;S0;S0;S1;S1;S1; S1;S1;S1; S1;S1;S1; S1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma k12dv_contact l K r : CBr l K [] ([S1] *> Dv *> [S0]^^4 *> r) -[tm]->* CHr l K [Tp; Tp; T1; T0; T0] ([S1] *> r).
Proof. unfold CBr, CHr, Dv. cbn [ls rs rc lpow Str_app app]. exact (c_k12dv (ls l K) r). Qed.
Lemma dn_k12dv b K3 P : AK (0 :: b :: K3) -> (4 <= fst (st (0%nat :: b :: K3)))%Z -> (1 <= snd (st (0%nat :: b :: K3)))%Z ->
  potD 1 (rev (0 :: b :: K3)) <= P ->
  Inv (rev (S b :: K3) ++ [1; 2; 0; 0]) /\ fs (rev (S b :: K3) ++ [1; 2; 0; 0]%nat) = (8 * snd (st (0%nat :: b :: K3)) + 18)%Z /\
  potD 1 (rev (S b :: K3) ++ [1; 2; 0; 0]) <= 2 * (length K3 + 1) * (P + 1) + 2 * (length K3 + 3).
Proof.
  intros HA0 H1 H2 HP. rewrite (pot_zip1 (b :: K3) 0) in HP. cbn [potK negb] in HP. revert HA0 H1 H2.
  cbn [AK st]. intros (_ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2.
  pose proof (hf_spec b). pose proof (hf_spec (S b)).
  assert (HJ : J (S b :: K3) [1; 2; 0; 0]).
  { split; [cbn [AK]; rewrite ES; cbn [fst]; split; [lia|exact HA]|]. cbn [st]. rewrite ES. cbn [AD]. unfold step.
    change (hf 0) with 0%Z. change (hf 1) with 0%Z. change (hf 2) with 1%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2. cbn [st]. rewrite ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. cbn [length Nat.even potD Nat.sub]. rewrite ?Nat.mul_0_r.
    pose proof (potK_exs (S b :: K3) true) as Q1. pose proof (exs_potK K3 true) as Q2. cbn [exs length] in Q1.
    assert (Q3 : 2 * S (length K3) * (S b - 1 + exs K3) <= 2 * S (length K3) * (P + 1)) by (apply Nat.mul_le_mono_l; lia).
    replace (length K3 + 1) with (S (length K3)) by lia. lia.
Qed.
Lemma k12dv_run D b K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: b :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> [S0]^^2 *> Dv *> [S0]^^4 *> r) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev (S b :: K3) ++ [1; 2; 0; 0])) (tc t1 *> r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  change (stkL (0 :: b :: K3)) with (2 :: (2 + b) :: stkL K3).
  change (tc t1 *> [S0]^^2 *> Dv *> [S0]^^4 *> r) with ([S1;S0;S0] *> Dv *> [S0]^^4 *> r).
  eapply evstep_trans; [apply st_merge1|].
  eapply evstep_trans; [apply k12dv_contact|].
  change (3 :: S (2 + b) :: stkL K3) with (stkL (1 :: S b :: K3)).
  pose proof (walk_turn (1 :: S b :: K3) 2 [T0; T0] [0; 0] eq_refl) as HW. cbn [repeat app] in HW.
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l (3 + n)) _ HW (ex_intro _ _ (or_intror eq_refl)))|].
  replace (rev (1 :: S b :: K3) ++ [2; 0; 0]) with (rev (S b :: K3) ++ [1; 2; 0; 0]) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
  apply evstep_refl.
Qed.
Definition mdv (q : nat) : nat := 2 * (2 * q + 1) * (q + 1) + 2 * (2 * q + 3).
Theorem endword_t1_Dv_g2_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (8 * Ew X + 4 * (Z.of_nat (mdv (length X)) + 1) + 12 * Z.of_nat (length X) + 24 <= 32 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [] Z + Z.of_nat c = -8 * (Eh [h] X - 2) + 8 + 32 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mdv (length X) + 1) + 12 * length X + 28 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> Dv *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc t1 *> r).
Proof.
  intros Hh HE HS. destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  rewrite app_assoc in S1, S2, S3, S4.
  destruct (preP_core ([h] ++ dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X + 1) by (rewrite B3, length_app, dg_len; cbn [length]; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  assert (F1 : (4 <= fst (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (F2 : (1 <= snd (st (0%nat :: b :: K3)))%Z) by (h01 h; lia).
  destruct (dn_k12dv b K3 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (S b :: K3) ++ [1; 2; 0; 0]) <= mdv (length X)) by (unfold mdv; replace (length K3) with (2 * length X) in I3 by (clear - LK;lia); (clear - I3;nia)).
  destruct (finish t1 [] (rev (S b :: K3) ++ [1; 2; 0; 0]) (mdv (length X)) (2 + length X) (or_intror eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_trans; [apply R1|].
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact (k12dv_run D' b K3 l (3 * j + n) _ B6)|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
Theorem endword_t1_Dv_g2_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (8 * Ew X + 4 * (Z.of_nat (mdv (length X)) + 1) + 32 * Z.of_nat (length X) + 20 <= 32 * 4 ^ Z.of_nat (length X))%Z ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [h'] Z + Z.of_nat c = -8 * (Eh [] X - 2) + 8 + 16 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mdv (length X) + 1) + 32 * length X + 44 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^2 *> Dv *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h'] Z) (tc t1 *> r).
Proof.
  intros LX HE HS. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  assert (F1 : (4 <= fst (st (0%nat :: b :: K3)))%Z) by lia.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (F2 : (1 <= snd (st (0%nat :: b :: K3)))%Z) by lia.
  destruct (dn_k12dv b K3 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (S b :: K3) ++ [1; 2; 0; 0]) <= mdv (length X)) by (unfold mdv; replace (length K3) with (2 * length X - 1) in I3 by lia; nia).
  destruct (finish2c t1 (rev (S b :: K3) ++ [1; 2; 0; 0]) (mdv (length X)) (1 + length X) (or_intror eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; (clear - LK;lia)) ltac:(clear - LX;lia) ltac:(rewrite ?p4S; (clear - HS I2 S4;lia))) as (h' & Z & k & cf & Hh' & A1 & A2 & A3 & A4 & A5 & R).
  exists h', Z, (k + 1 + j), (4 + cf). split; [exact Hh'|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; rewrite ?p4S in A4; h01 h'; (clear - A4 I2 S3 S4;lia)|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_trans; [apply R1|].
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact (k12dv_run D' b K3 l (3 * j + n) _ B6)|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
Lemma potD_dgE X : forall pos E, E <> [] -> Nat.even (length E) = true ->
  potD pos (dg X ++ E) <= 2 * length X * (pos + 2 * length X) + potD (pos + 2 * length X) E.
Proof.
  induction X as [|x v IH]; intros pos E HE HV.
  - cbn [dg app length]. replace (pos + 2 * 0) with pos by lia. lia.
  - cbn [dg]. destruct (pdig_ab x) as (a & b & -> & Ha & Hb). cbn [app].
    assert (HR : dg v ++ E <> []) by (intro E0; apply app_eq_nil in E0; tauto).
    assert (HL : Nat.even (length (dg v ++ E)) = true) by (rewrite length_app, dg_len, Nat.add_comm, Nat.even_add_mul_2; exact HV).
    rewrite potD_cons by discriminate. rewrite (potD_cons _ b _ HR). cbn [length]. rewrite evS, HL. cbn [negb].
    specialize (IH (S (S pos)) E HE HV).
    replace (pos + 2 * S (length v)) with (S (S pos) + 2 * length v) by lia.
    replace (a - 1) with 0 by lia. assert (b - 1 <= 1) by lia. nia.
Qed.
Definition mde (q : nat) : nat := 2 * q * (2 * q + 2) + 4 * (2 * q + 3).
Lemma dv_cells Hd X g l n r : g <= 3 ->
  cfgR l n (regP Hd X) (tc tE *> [S0]^^g *> Dv *> r) = cfgR l n (enc (2 :: (Hd ++ dg X ++ [0]) ++ [g; 1; 0])) (tc tE *> r).
Proof.
  intro Hg. unfold regP. change (2 :: (Hd ++ dg X ++ [0]) ++ [g; 1; 0]) with (((2 :: Hd) ++ dg X ++ [0]) ++ [g; 1; 0]).
  rewrite (enc_app _ [g; 1; 0]). unfold cfgR, CHr. rewrite rs_app. do 3 f_equal.
  destruct g as [|[|[|[|g]]]]; [reflexivity|reflexivity|reflexivity|reflexivity|lia].
Qed.
Lemma dn_tEdv A g : g <= 3 -> Inv A -> (1 <= fst (fin A))%Z -> (0 <= snd (fin A))%Z ->
  Inv (A ++ [g; 1; 0]) /\ fs (A ++ [g; 1; 0]) = (4 * Z.of_nat g + 8 * snd (fin A))%Z.
Proof.
  intros Hg HI HF HF2. unfold Inv, fs, fin in *. rewrite stD_app. destruct (stD (0, 0)%Z A) as [s t] eqn:ES. cbn [fst snd] in *. split.
  - apply AD_app. split; [exact HI|]. rewrite ES. cbn [AD]. unfold step. pose proof (hf_spec g). change (hf 1) with 0%Z. change (hf 0) with 0%Z.
    cbn [fst snd]. repeat split; lia.
  - cbn [stD]. unfold step. cbn [fst snd]. lia.
Qed.
Theorem endword_tE_Dv_law_hd g h X : g <= 3 -> h <= 1 -> (2 <= Ew X)%Z ->
  (8 * Ew X + 4 * (Z.of_nat (mde (length X)) + 1) + 12 * Z.of_nat (length X) + 40 <= 32 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [] Z + Z.of_nat c = -8 * (Eh [h] X - Z.of_nat g) - 16 + 32 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mde (length X) + 1) + 12 * length X + 24 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^g *> Dv *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc tE *> r).
Proof.
  intros Hg Hh HE HS. destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4). pose proof (p4pos (length X)) as HP4.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_tEdv ([h] ++ dg X ++ [0]) g Hg S1 ltac:(h01 h; lia) ltac:(h01 h; lia)) as [I1 I2].
  assert (Hm : potD 1 (([h] ++ dg X ++ [0]) ++ [g; 1; 0]) <= mde (length X)).
  { rewrite <- !app_assoc. cbn [app]. rewrite potD_cons by (intro E; apply app_eq_nil in E; destruct E; discriminate).
    replace (length (dg X ++ [0; g; 1; 0])) with (2 * (length X + 2)) by (rewrite length_app, dg_len; cbn [length]; lia).
    replace (Nat.even (2 * (length X + 2))) with true by (symmetry; rewrite Nat.even_mul; reflexivity).
    pose proof (potD_dgE X 2 [0; g; 1; 0] ltac:(discriminate) eq_refl) as H. cbn [potD length Nat.even Nat.sub] in H. unfold mde.
    replace (h - 1) with 0 by lia. assert (g - 1 <= 2) by lia. clear - H H0 HE HU Hg S2 S3 S4;nia. }
  destruct (finish tE [] (([h] ++ dg X ++ [0]) ++ [g; 1; 0]) (mde (length X)) (2 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite !length_app, dg_len; cbn [length]; (clear;lia)) ltac:(clear;lia) ltac:(h01 h; (clear - HS I2 S4;lia))) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. rewrite (dv_cells [h] X g l n _ Hg). apply R.
Qed.
Theorem endword_tE_Dv_law_nil g X : g <= 3 -> 1 <= length X -> (2 <= Ew X)%Z ->
  (8 * Ew X + 4 * (Z.of_nat (mde (length X)) + 1) + 32 * Z.of_nat (length X) + 56 <= 32 * 4 ^ Z.of_nat (length X))%Z ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [h'] Z + Z.of_nat c = -8 * (Eh [] X - Z.of_nat g) - 16 + 16 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mde (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^g *> Dv *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> r).
Proof.
  intros Hg LX HE HS. pose proof (Inv_dg0 X ltac:(lia)) as S1. destruct (fin_dg0 X) as [S3 S4]. pose proof (p4pos (length X)) as HP4.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_tEdv (dg X ++ [0]) g Hg S1 ltac:(lia) ltac:(lia)) as [I1 I2].
  assert (Hm : potD 1 ((dg X ++ [0]) ++ [g; 1; 0]) <= mde (length X)).
  { rewrite <- !app_assoc. cbn [app].
    pose proof (potD_dgE X 1 [0; g; 1; 0] ltac:(discriminate) eq_refl) as H. cbn [potD length Nat.even Nat.sub] in H. unfold mde.
    assert (g - 1 <= 2) by lia. clear - H H0 HE HU Hg LX S3 S4;nia. }
  destruct (finish2c tE ((dg X ++ [0]) ++ [g; 1; 0]) (mde (length X)) (1 + length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite !length_app, dg_len; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (h' & Z & k & c & Hh' & A1 & A2 & A3 & A4 & A5 & R).
  exists h', Z, k, c. split; [exact Hh'|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; rewrite ?p4S in A4; h01 h'; lia|]. split; [lia|].
  intros l n r. rewrite (dv_cells [] X g l n _ Hg). apply R.
Qed.
End lin3e126_dv.

Module lin3e126_foldz.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e17_val lin3e82_word lin3e51_wake lin3e51_wakef lin3e51_vbf
 lin3e51_sweepv lin3e93_frz lin3e93_sweep lin3e107_frzv lin3e107_sweep lin3e15_psi lin3e17_any lin3e107_cfold lin3e126_frz2 lin3e126_dv.
Definition mk2Z (n0 q : Z) : Z := (2 * (n0 + 4) * (2 * (n0 + 1) * (q + 1) + 2 * n0 * q + 4 * (n0 + 5) + 1))%Z.
Lemma mk2_Z n0 q : mk2Z (Z.of_nat n0) (Z.of_nat q) = Z.of_nat (mk2 n0 q). Proof. unfold mk2Z, mk2. lia. Qed.
Definition mdvZ (q : Z) : Z := (2 * (2 * q + 1) * (q + 1) + 2 * (2 * q + 3))%Z.
Lemma mdv_Z q : mdvZ (Z.of_nat q) = Z.of_nat (mdv q). Proof. unfold mdvZ, mdv. lia. Qed.
Definition mdeZ (q : Z) : Z := (2 * q * (2 * q + 2) + 4 * (2 * q + 3))%Z.
Lemma mde_Z q : mdeZ (Z.of_nat q) = Z.of_nat (mde q). Proof. unfold mdeZ, mde. lia. Qed.
Definition bneedG (p : nat) : N := 8 * lin3e0_fastphi.LpF (p - 1) + 4 * N.of_nat p + 12 - N.of_nat (fzcl p).
Definition bchkG (p : nat) (g2 : N) : bool :=
  (Nat.leb 3 p && (N.of_nat (fzcl p) <=? 8 * lin3e0_fastphi.LpF (p - 1) + 4 * N.of_nat p + 12)%N && (bneedG p <=? g2)%N)%bool.
Lemma bchkG_ok p g2 : bchkG p g2 = true ->
  (3 <= p)%nat /\ (bneedG p <= g2)%N /\ True /\
  exists Y, Tp :: T1 :: Y = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) /\ fzr p = T0 :: T1 :: Y /\
    (N.to_nat (bneedG p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9)%nat.
Proof.
  unfold bchkG. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply N.leb_le in H2. apply N.leb_le in H3.
  destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  pose proof (fzcl_eq p) as EC. rewrite EF in EC. cbn [rl rtl] in EC.
  unfold bneedG in *. rewrite lin3e0_fastphi.LpF_eq in *. rewrite LpN_eq in *.
  split; [exact H1|]. split; [exact H3|]. split; [exact I|].
  exists Y. split; [exact EY|]. split; [exact EF|]. cbn [rl rtl]. lia.
Qed.
Definition isZ (s : sst) : bool := match s with (K1, _, _, Iv) => Nat.eqb (bres Iv) 2 | _ => false end.
Definition pZ (s : sst) (p : nat) : nat := if isZ s then p - 1 else pX s p.
Definition bnZ (s : sst) (p : nat) : N := if isZ s then bneedG p else bnX s p.
Definition frz2F (Hd : list nat) (q : nat) (Iv : Z) (pm : nat) : option sst :=
  match Hd with
  | [hd] => if ((Z.of_nat hd <=? 1) && (0 <=? lval [hd] q Iv)
                && (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 46 <=? 4 * lval [hd] q Iv + 16 * p4 q * (1 - Z.of_nat hd))
                && (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 43 <=? Z.of_N (6 * LpN pm)))%Z
            then (if (0 <=? 4 * Iv + 2 - (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40))%Z
                  then Some (KE, [0%nat], S q, 4 * Iv + 2 - (Z.of_N (6 * LpN pm) - 3))%Z
                  else if (4 * Iv + 2 <? -5 * (Z.of_nat q + 1))%Z
                       then Some (KE, [1%nat], S q, 4 * Iv + 2 - (Z.of_N (6 * LpN pm) - 3))%Z else None)
            else None
  | _ => if ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv)
             && (4 * (mk2Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q + 18 <=? 4 * lval [] q Iv)
             && (4 * (mk2Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q + 15 <=? Z.of_N (6 * LpN pm)))%Z
         then Some (KE, [], S q, 4 * Iv + 2 - (Z.of_N (6 * LpN pm) - 3))%Z else None
  end.
Definition vfrzZ (s : sst) (p : nat) (g2 : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) =>
      if Nat.eqb (bres Iv) 2 then (if bchkG p g2 then frz2F Hd q Iv (p - 1) else None) else vfrzX s p g2
  | _ => vfrzX s p g2
  end.
Tactic Notation "dif" hyp(H) ident(C) := match type of H with (if ?c then _ else _) = _ => destruct c eqn:C; [|try discriminate H] end.
Definition wakeF (Hd : list nat) (q : nat) (Iv : Z) (X0 : N) : option sst :=
  match Hd with
  | [hd] => if ((Z.of_nat hd <=? 1) && (0 <=? lval [hd] q Iv)
                && (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 46 <=? 4 * lval [hd] q Iv + 16 * p4 q * (1 - Z.of_nat hd))
                && (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 43 <=? Z.of_N X0))%Z
            then (if (0 <=? 4 * Iv + 2 - (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40))%Z
                  then Some (KE, [0%nat], S q, 4 * Iv + 2 - (Z.of_N X0 - 3))%Z
                  else if (4 * Iv + 2 <? -5 * (Z.of_nat q + 1))%Z
                       then Some (KE, [1%nat], S q, 4 * Iv + 2 - (Z.of_N X0 - 3))%Z else None)
            else None
  | _ => if ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv)
             && (4 * (mk2Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q + 18 <=? 4 * lval [] q Iv)
             && (4 * (mk2Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q + 15 <=? Z.of_N X0))%Z
         then Some (KE, [], S q, 4 * Iv + 2 - (Z.of_N X0 - 3))%Z else None
  end.
(* The step of a register on K1 into a word that wakes, residue b, first blank N0 - 3, from the two machine laws at b (wake_nil, wake_hd).
   The word obj and what is left of it, Beh, are arbitrary; frz2F is wakeF with X0 = 6 LpN pm. *)
Definition wake_nil b N0 (obj Beh : side -> side) := forall X, 1 <= length X -> (8 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X) (length X)) + 1) + 12 * Z.of_nat (length X) + 18 <= 4 * Ew X)%Z ->
  4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 15 <= N0 ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [] Z + Z.of_nat c = 4 * (Eh [] X - Z.of_nat b) + 2)%Z /\ c <= 4 * (mk2 (2 * length X) (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgK K1 [] X l n ([S0]^^b *> obj r) -[tm]->* cfgK KE [] Z l (3 * k + n) ([S0]^^(N0 - 3 - c) *> Beh r).
Definition wake_hd b N0 (obj Beh : side -> side) := forall h X, h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= N0 ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * (Eh [h] X - Z.of_nat b) + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgK K1 [h] X l n ([S0]^^b *> obj r) -[tm]->* cfgK KE [h'] Z l (3 * k + n) ([S0]^^(N0 - 3 - c) *> Beh r).
Theorem wake_core Hd q Iv X0 obj Beh Mo Mb s1 : (forall r, obj r = Mo *> r) -> (forall r, Beh r = Mb *> r) ->
  wake_nil (bres Iv) (N.to_nat X0) obj Beh -> wake_hd (bres Iv) (N.to_nat X0) obj Beh -> wakeF Hd q Iv X0 = Some s1 ->
  forall W G, Rep (K1, Hd, q, Iv) W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgK K1 Hd W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> Beh r) /\
  n' + clS s1 W' + N.to_nat G' + length Mb = n + cl K1 Hd W + N.to_nat G + length Mo.
Proof.
  intros EO EB LN LH HV W G HR. pose proof HR as (Hne & LW & HH & HX). unfold wakeF in HV.
  assert (ER : Z.of_N X0 = Z.of_nat (N.to_nat X0)) by lia. set (N0 := N.to_nat X0) in *. rewrite ER in *.
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
  + dif HV C. bools. apply Some_inj in HV.
    replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
    destruct (LN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    assert (ES : s1 = (KE, [], S q, 4 * Iv + 2 - Z.of_nat (N0 - 3))%Z) by (subst s1; repeat f_equal; lia).
    rewrite ES.
    apply (fin_stepC K1 [] Iv W G KE [] (S q) (4 * Iv + 2)%Z (N0 - 3) (4 * (mk2 (2 * q) q + 1) + 12 * q + 12) X
             obj Beh Mo Mb EO EB).
    -- intros l n r. apply R.
    -- lia.
    -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. intros l0 n0 r0. apply RL.
  + dif HV C. bools.
    replace (2 * Z.of_nat q + 1)%Z with (Z.of_nat (2 * q + 1)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
    destruct (LH hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], S q, 4 * Iv + 2 - Z.of_nat (N0 - 3))%Z).
    { dif HV C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
      - dif HV C3. bools. apply Some_inj in HV. subst s1. rewrite D1 by lia. repeat f_equal. lia. }
    rewrite ES.
    apply (fin_stepC K1 [hd] Iv W G KE [h'] (S q) (4 * Iv + 2)%Z (N0 - 3) (4 * (mk2 (2 * q + 1) q + 1) + 32 * q + 40) X
             obj Beh Mo Mb EO EB).
    -- intros l n r. apply R.
    -- lia.
    -- exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. intros l0 n0 r0. apply RL.
Qed.
Theorem vfrzZC_ok s p g2 s1 : vfrzZ s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (pZ s p))) (Db *> [S0]^^(N.to_nat (g2 - bnZ s p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (pZ s p) (N.to_nat (g2 - bnZ s p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrzZ in HV. unfold pZ, bnZ, isZ.
  destruct k; try exact (vfrzXC_ok _ p g2 s1 HV W G HR).
  destruct (Nat.eqb (bres Iv) 2) eqn:CO; [|exact (vfrzXC_ok _ p g2 s1 HV W G HR)].
  pose proof HR as (Hne & LW & HH & HE). cbn [cfgS clS kT isV] in *. apply Nat.eqb_eq in CO.
  destruct (bchkG p g2) eqn:CB; [|discriminate]. destruct (bchkG_ok p g2 CB) as (Hp & Hg2 & _ & Y & EY & EF & HN).
  assert (Eg : N.to_nat g2 = N.to_nat (bneedG p) + N.to_nat (g2 - bneedG p)) by lia.
  assert (EZ : forall x, fzB p x = fzV Y x) by (intro x; unfold fzB, fzV; rewrite EF; reflexivity).
  rewrite dts_dtsN, Eg.
  change (trainR (dts (p - 1)) (Db *> [S0]^^(N.to_nat (g2 - bneedG p)) *> ?r)) with (fbehind (p - 1) (N.to_nat (g2 - bneedG p)) r).
  set (g := N.to_nat (g2 - bneedG p)) in *. set (Nb := N.to_nat (bneedG p)) in *.
  assert (Hp' : 2 <= p - 1) by lia. pose proof (Lp_pos (p - 1)) as HLp.
  assert (EN : N.to_nat (6 * LpN (p - 1)) = 6 * Lp (p - 1)) by (rewrite LpN_eq; lia).
  refine (wake_core Hd q Iv (6 * LpN (p - 1)) (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind (p - 1) g r) _ _ s1
    (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L (p - 1) g r) _ _ HV W G HR); rewrite CO, EN.
  - intros X A B C D. destruct (frozen_t1_g2_law_nil (p - 1) Y Hp' EY Nb g HN X A B C D) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    exists Z, kk, c. repeat (split; [assumption|]). intros l n r. rewrite EZ. apply RL.
  - intros h X A0 A B C D. destruct (frozen_t1_g2_law_hd (p - 1) Y Hp' EY Nb g HN h X A0 A B C D) as (h' & Z & kk & c & A6 & A1 & A2 & A3 & A4 & A5 & RL).
    exists h', Z, kk, c. repeat (split; [assumption|]). intros l n r. rewrite EZ. apply RL.
Qed.
Definition vendV (s : sst) (g : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) =>
      if Nat.eqb (bres Iv) 2 then
        match Hd with
        | [hd] => if ((Z.of_nat hd <=? 1) && (8 <=? lval [hd] q Iv)
                      && (8 * lval [hd] q Iv + 4 * (mdvZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 24 <=? 32 * p4 q * (Z.of_nat hd + 1))
                      && (4 * (mdvZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 28 <=? Z.of_N g))%Z
                  then Some (K1, [], (2 + q)%nat, -8 * Iv + 8 + 32 * p4 q - Z.of_N g)%Z else None
        | _ => if ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv)
                   && (8 * lval [] q Iv + 4 * (mdvZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 20 <=? 32 * p4 q)
                   && (4 * (mdvZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 44 <=? Z.of_N g))%Z
               then (if (0 <=? -8 * Iv + 8 + 16 * p4 q - (4 * (mdvZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 44))%Z
                     then Some (K1, [0%nat], (1 + q)%nat, -8 * Iv + 8 + 16 * p4 q - Z.of_N g)%Z
                     else if (-8 * Iv + 8 + 16 * p4 q <? -5 * (Z.of_nat q + 1))%Z
                          then Some (K1, [1%nat], (1 + q)%nat, -8 * Iv + 8 + 16 * p4 q - Z.of_N g)%Z else None)
               else None
        end
      else None
  | (KE, Hd, q, Iv) =>
        match Hd with
        | [hd] => if ((Z.of_nat hd <=? 1) && (2 <=? lval [hd] q Iv)
                      && (8 * lval [hd] q Iv + 4 * (mdeZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 40 <=? 32 * p4 q * (Z.of_nat hd + 1))
                      && (4 * (mdeZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 24 <=? Z.of_N g))%Z
                  then Some (KE, [], (2 + q)%nat, -8 * Iv - 16 + 32 * p4 q - Z.of_N g)%Z else None
        | _ => if ((1 <=? Z.of_nat q) && (2 <=? lval [] q Iv)
                   && (8 * lval [] q Iv + 4 * (mdeZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 56 <=? 32 * p4 q)
                   && (4 * (mdeZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40 <=? Z.of_N g))%Z
               then (if (0 <=? -8 * Iv - 16 + 16 * p4 q - (4 * (mdeZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40))%Z
                     then Some (KE, [0%nat], (1 + q)%nat, -8 * Iv - 16 + 16 * p4 q - Z.of_N g)%Z
                     else if (-8 * Iv - 16 + 16 * p4 q <? -5 * (Z.of_nat q + 1))%Z
                          then Some (KE, [1%nat], (1 + q)%nat, -8 * Iv - 16 + 16 * p4 q - Z.of_N g)%Z else None)
               else None
        end
  | _ => None
  end.
Theorem vendVC_ok s g s' : vendV s g = Some s' -> StepOKC s (fun r => Dv *> [S0]^^(N.to_nat g) *> r) (10 + N.to_nat g) s'.
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vendV in HV. cbn [cfgS clS].
  change (10 + N.to_nat g) with (length Dv + N.to_nat g).
  destruct k; cbn [isV kT] in *; [| |discriminate].
  -
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + dif HV C. bools. rewrite mde_Z in *.
      destruct (landingC KE [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (endword_tE_Dv_law_nil (bres Iv) X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (ES : s' = (KE, [h'], (1 + q)%nat, -8 * Iv - 16 + 16 * 4 ^ Z.of_nat q - Z.of_N g)%Z).
      { dif HV C2.
        - bools. apply Some_inj in HV. subst s'. rewrite D0 by lia. reflexivity.
        - dif HV C3. bools. apply Some_inj in HV. subst s'. rewrite D1 by lia. reflexivity. }
      rewrite ES.
      apply (norm_stepC KE [] q Iv W G KE [h'] (1 + q) (-8 * Iv - 16 + 16 * 4 ^ Z.of_nat q)%Z (4 * (mde q + 1) + 32 * q + 40) g (fun r => Dv *> r) Dv X (fun _ => eq_refl)).
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * endmid g.
    + dif HV C. bools. rewrite mde_Z in *. apply Some_inj in HV. subst s'.
      destruct (landingC KE [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (endword_tE_Dv_law_hd (bres Iv) hd X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      apply (norm_stepC KE [hd] q Iv W G KE [] (2 + q) (-8 * Iv - 16 + 32 * 4 ^ Z.of_nat q)%Z (4 * (mde q + 1) + 12 * q + 24) g (fun r => Dv *> r) Dv X (fun _ => eq_refl)).
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * endmid g.
  -
    destruct (Nat.eqb (bres Iv) 2) eqn:CO; [|discriminate]. apply Nat.eqb_eq in CO.
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + dif HV C. bools. rewrite mdv_Z in *.
      destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
      destruct (endword_t1_Dv_g2_law_nil X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (ES : s' = (K1, [h'], (1 + q)%nat, -8 * Iv + 8 + 16 * 4 ^ Z.of_nat q - Z.of_N g)%Z).
      { dif HV C2.
        - bools. apply Some_inj in HV. subst s'. rewrite D0 by lia. reflexivity.
        - dif HV C3. bools. apply Some_inj in HV. subst s'. rewrite D1 by lia. reflexivity. }
      rewrite ES.
      apply (norm_stepC K1 [] q Iv W G K1 [h'] (1 + q) (-8 * Iv + 8 + 16 * 4 ^ Z.of_nat q)%Z (4 * (mdv q + 1) + 32 * q + 44) g (fun r => Dv *> r) Dv X (fun _ => eq_refl)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [lia|]. split; [lia|]. rewrite CO. intros l n r. apply RL.
      * endmid g.
    + dif HV C. bools. rewrite mdv_Z in *. apply Some_inj in HV. subst s'.
      destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
      destruct (endword_t1_Dv_g2_law_hd hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      apply (norm_stepC K1 [hd] q Iv W G K1 [] (2 + q) (-8 * Iv + 8 + 32 * 4 ^ Z.of_nat q)%Z (4 * (mdv q + 1) + 12 * q + 28) g (fun r => Dv *> r) Dv X (fun _ => eq_refl)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. rewrite CO. intros l n r. apply RL.
      * endmid g.
Qed.
Inductive zobj := ZO (o : sobj) | ZV (hs : list N) (g : N).
Definition objZ (o : zobj) (r : side) : side :=
  match o with ZO o => objsV [o] r | ZV hs g => trainR (map N.to_nat hs) (Dv *> [S0]^^(N.to_nat g) *> r) end.
Definition olenZ1 (o : zobj) : nat := match o with ZO o => olen1 o | ZV hs g => tlenN hs + (10 + N.to_nat g) end.
Fixpoint olenZ (os : list zobj) : nat := match os with [] => 0 | o :: t => olenZ1 o + olenZ t end.
Definition vobjZ (s : sst) (o : zobj) : option sst :=
  match o with
  | ZO (OB p g2) => match vfrzZ s p g2 with
                    | Some s1 => match vtrain s1 (dtsN (pZ s p)) with Some s2 => vend s2 false (g2 - bnZ s p) | None => None end
                    | None => None
                    end
  | ZO o => vobj s o
  | ZV hs g => match vtrain s hs with Some s1 => vendV s1 g | None => None end
  end.
Fixpoint vsweepZ (s : sst) (os : list zobj) : option sst :=
  match os with [] => Some s | o :: t => match vobjZ s o with Some s1 => vsweepZ s1 t | None => None end end.
Theorem vobjZC_ok s o s' : vobjZ s o = Some s' -> StepOKC s (objZ o) (olenZ1 o) s'.
Proof.
  intro H. destruct o as [[gs g|p g2|hs g]|hs g]; cbn [vobjZ objZ olenZ1] in *.
  - exact (vobjXC_ok s (OA gs g) s' H).
  - destruct (vfrzZ s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pZ s p))) as [s2|] eqn:E2; [|discriminate].
    pose proof (StepOKC_trans s1 _ _ s2 _ _ s' (vtrainC_ok (dtsN (pZ s p)) s1 s2 E2) (vendC_ok s2 false (g2 - bnZ s p) s' H)) as B.
    intros W G HR l n r. destruct (vfrzZC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|]. split.
    + eapply evstep_trans; [exact R1|exact R2].
    + rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. cbn [olen1]. lia.
  - exact (vobjXC_ok s (OT hs g) s' H).
  - destruct (vtrain s hs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKC_trans s _ _ s1 _ _ s' (vtrainC_ok hs s s1 E1) (vendVC_ok s1 g s' H)).
Qed.
Lemma olenZ_O os : olenZ (map ZO os) = olen os.
Proof. induction os as [|o t IH]; [reflexivity|]. cbn [map olenZ olen olenZ1]. rewrite IH. reflexivity. Qed.
Lemma vfrzX_Z s p g2 s1 : vfrzX s p g2 = Some s1 -> vfrzZ s p g2 = Some s1 /\ pZ s p = pX s p /\ bnZ s p = bnX s p.
Proof.
  destruct s as [[[k Hd] q] Iv]. intro H. unfold vfrzZ, pZ, bnZ, isZ. destruct k; try (split; [exact H|split; reflexivity]).
  destruct (Nat.eqb (bres Iv) 2) eqn:CO; [|split; [exact H|split; reflexivity]].
  apply Nat.eqb_eq in CO. unfold vfrzX in H. cbv zeta in H. rewrite CO in H. cbn [Nat.eqb] in H. rewrite andb_false_r in H. discriminate.
Qed.
Lemma vobjX_Z s o s' : vobjX s o = Some s' -> vobjZ s (ZO o) = Some s'.
Proof.
  destruct o as [gs g|p g2|hs g]; cbn [vobjX vobjZ]; try (intro H; exact H).
  destruct (vfrzX s p g2) as [s1|] eqn:E; [|discriminate]. destruct (vfrzX_Z s p g2 s1 E) as (-> & -> & ->). intro H; exact H.
Qed.
Theorem vsweepX_Z os : forall s s', vsweepX s os = Some s' -> vsweepZ s (map ZO os) = Some s'.
Proof.
  induction os as [|o t IH]; intros s s' H; [exact H|]. cbn [vsweepX] in H. cbn [map vsweepZ].
  destruct (vobjX s o) as [s1|] eqn:E; [|discriminate]. rewrite (vobjX_Z s o s1 E). exact (IH s1 s' H).
Qed.
End lin3e126_foldz.

Module lin3e133_vlife.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3c1_entry lin3r6_desc lin3c2_coll lin3e51_blife
 lin3e51_wake lin3e51_vb lin3e90_dig lin3s3_vdesc lin3s5_vdesc lin3e52_odd lin3e52_even lin3e54_wake0 lin3e107_frzv lin3e126_dv.
Definition cV (q : nat) : nat := match roundT (XV q (2 * Lp q - 1)) (TV q (2 * Lp q - 1)) with Some (_, _, c) => c | None => 0 end.
Lemma cV_eq q : 1 <= q -> roundT (XV q (2 * Lp q - 1)) (TV q (2 * Lp q - 1)) = Some (XV q (2 * Lp q - 2), TV q (2 * Lp q - 2), cV q).
Proof.
  intro Hq. pose proof (Lp_pos q) as HL. destruct (conjVO q (2 * Lp q - 1) Hq ltac:(lia)) as [c Hc].
  replace (2 * Lp q - 1 - 1) with (2 * Lp q - 2) in Hc by lia. unfold cV, XV, TV. rewrite Hc. reflexivity.
Qed.
Definition bV (q : nat) : nat := usedF (FVO (S q)) (2 * Lp (S q) - 2) (2 * Lp (S q) - 2) + usedEnd (FVO (S q)) + cV q.
Fixpoint DV (q : nat) : nat := match q with O => 0 | S q' => match q' with O => 36 | S _ => bV q' + DV q' end end.
Fixpoint dstkV (q : nat) : list nat := match q with O => [] | S q' => match q' with O => [] | S _ => dstkV q' ++ [2; gtok (S q')] end end.
Definition NV (p : nat) : nat := cV p + DV p.
Lemma DV_S q : 1 <= q -> DV (S q) = bV q + DV q.
Proof. destruct q; [lia|reflexivity]. Qed.
Lemma dstkV_S q : 1 <= q -> dstkV (S q) = dstkV q ++ [2; gtok (S q)].
Proof. destruct q; [lia|reflexivity]. Qed.
Theorem Vdesc q : 1 <= q -> forall l0 g r,
  cfgR l0 2 (XV q (2 * Lp q - 2)) (tc (TV q (2 * Lp q - 2)) *> [S0]^^(DV q + g) *> r) -[tm]->* lin3w_wipe.CHr l0 (dstkV q) WdV ([S0]^^g *> r).
Proof.
  induction q as [|q IH]; intros Hq l0 g r; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0].
  - change (DV 1) with 36. rewrite zeros_add.
    pose proof XVfin_eq as EX. pose proof TVfin_eq as ET. unfold vfin in EX, ET. rewrite EX, ET.
    exact (deathV l0 ([S0]^^g *> r)).
  - assert (Hq1 : 1 <= q) by lia. pose proof (Lp_pos (S q)) as HL.
    rewrite (DV_S q Hq1), (dstkV_S q Hq1).
    pose proof (fstepV q (2 * Lp (S q) - 2) 2 (bV q + DV q + g) l0 r _ _ (cV q) Hq1 ltac:(lia) (cV_eq q Hq1) ltac:(unfold bV; lia)) as R1.
    eapply evstep_trans; [exact R1|].
    replace (bV q + DV q + g - (usedF (FVO (S q)) (2 * Lp (S q) - 2) (2 * Lp (S q) - 2) + usedEnd (FVO (S q)) + cV q)) with (DV q + g) by (unfold bV; lia).
    eapply evstep_trans; [exact (IH Hq1 _ g r)|].
    unfold lin3w_wipe.CHr. rewrite lin3d26_debris.ls_app'.
    replace (6 + 3 * (2 * Lp (S q) - 2) + 2) with (gtok (S q)) by (unfold gtok; lia).
    apply evstep_refl.
Qed.
Lemma fzV_split p : 1 <= p -> exists Y,
  fzVw (S p) = T1 :: Y /\ Tp :: T1 :: Y = XV p (2 * Lp p - 1) /\ vtail (blk (S p) (Lp (S p) - 1)) = TV p (2 * Lp p - 1).
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as H5.
  assert (EB : blk (S p) (Lp (S p) - 1) = pA :: blk p (Lp p - 2)).
  { cbn [Lp]. replace (4 * Lp p + 1 - 1) with (4 * Lp p) by lia.
    rewrite (blkS_A p) by lia. f_equal. f_equal. lia. }
  destruct (blk_split p (Lp p - 2) Hp) as (w & x & Hw).
  exists (T0 :: enc (dg w ++ [phi_ x])).
  unfold fzVw, XV, TV, phiVO, phiVO_hw. cbn [fst snd].
  replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia.
  cbn [fst snd]. rewrite EB, Hw.
  replace (pA :: w ++ [x]) with ((pA :: w) ++ [x]) by reflexivity.
  rewrite removelast_snoc, last_snoc.
  split; [|split].
  - cbn [dg pdig app enc dt repeat]. reflexivity.
  - unfold vbody. rewrite removelast_snoc, last_snoc. reflexivity.
  - unfold vtail. rewrite !last_snoc. reflexivity.
Qed.
Fixpoint wtlV (q : nat) : list rt :=
  match q with
  | O => []
  | S q' => match q' with O => repeat Tp 30 ++ [T0; T0] ++ repeat Tp 5 ++ [T1; T1; T0]
                        | S _ => repeat Tp (6 * Lp (S q') - 1) ++ T1 :: T0 :: wtlV q' end
  end.
Lemma wtlV_S q : 1 <= q -> wtlV (S q) = repeat Tp (6 * Lp (S q) - 1) ++ T1 :: T0 :: wtlV q.
Proof. destruct q; [lia|reflexivity]. Qed.
Lemma walk_dstkV q : 1 <= q -> walk (dstkV q) WdV = Some (Tp :: wtlV q).
Proof.
  induction q as [|q IH]; intro Hq; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0]; [reflexivity|].
  assert (Hq1 : 1 <= q) by lia.
  rewrite (dstkV_S q Hq1), walk_app, (IH Hq1), (wtlV_S q Hq1). pose proof (Lp_pos (S q)) as HL.
  assert (G2 : 2 <= gtok (S q)) by (unfold gtok; lia).
  cbn [walk nz andb]. replace (2 <=? gtok (S q)) with true by (symmetry; apply Nat.leb_le; exact G2).
  cbn [Nat.leb andb]. unfold wstep. cbn [Nat.sub repeat app tl0 nz].
  replace (gtok (S q) - 2) with (S (6 * Lp (S q) - 1)) by (unfold gtok; lia). reflexivity.
Qed.
Lemma rs_wtlV q r : 1 <= q -> rs (wtlV q) r = [S0]^^(6 * Lp q) *> trainR (dts q) (Dv *> r).
Proof.
  induction q as [|q IH]; intro Hq; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0]; [reflexivity|].
  assert (Hq1 : 1 <= q) by lia.
  rewrite (wtlV_S q Hq1). cbn [dts trainR]. rewrite rs_repP. cbn [rs rc]. rewrite (IH Hq1). pose proof (Lp_pos (S q)) as HL.
  change ([S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp q) *> trainR (dts q) (Dv *> r))
    with (S0 >> mk6 *> [S0]^^(6 * Lp q) *> trainR (dts q) (Dv *> r)).
  rewrite zeros_S. replace (S (6 * Lp (S q) - 1)) with (6 * Lp (S q)) by lia. reflexivity.
Qed.
Definition clV (q s : nat) : nat := rl (XV q s) + tlen (TV q s).
Lemma level_costV q : 1 <= q -> bV q + clV (S q) (2 * Lp (S q) - 2) = 6 * Lp (S q) + 6 + clV q (2 * Lp q - 2).
Proof.
  intro Hq. pose proof (Lp_pos (S q)) as HL.
  assert (HF : famOK (FVO (S q))) by (cbn; lia).
  pose proof (usedF_eq (FVO (S q)) (2 * Lp (S q) - 2) (2 * Lp (S q) - 2) HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd] in U.
  destruct (phiF_end (FVO (S q)) HF) as [c0 Hc0].
  pose proof (roundT_c _ _ _ _ _ Hc0) as UE. fold (usedEnd (FVO (S q))) in UE.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C2. cbn [phiF] in C2.
  destruct (vshed_out_split q Hq) as (Y & HY1 & HY2 & HY3).
  rewrite HY1, HY3 in C2.
  pose proof (roundT_cells _ _ _ _ _ (cV_eq q Hq)) as C1. rewrite <- HY2 in C1.
  cbn [rl rtl] in C1, C2.
  unfold bV, clV, XV, TV in *. rewrite <- UE. lia.
Qed.
Lemma DV_closed q : 1 <= q -> DV q + clV q (2 * Lp q - 2) = 8 * Lp q + 4 * q + 5.
Proof.
  induction q as [|q IH]; intro Hq; [lia|].
  destruct (Nat.eq_dec q 0) as [->|Hq0]; [reflexivity|].
  assert (Hq1 : 1 <= q) by lia. specialize (IH Hq1). pose proof (level_costV q Hq1) as LC.
  rewrite (DV_S q Hq1). cbn [Lp]. cbn [Lp] in LC. lia.
Qed.
Theorem NV_closed p : 1 <= p -> NV p + clV p (2 * Lp p - 1) = 8 * Lp p + 4 * p + 8.
Proof.
  intro Hp. pose proof (DV_closed p Hp) as D. pose proof (roundT_cells _ _ _ _ _ (cV_eq p Hp)) as C1.
  unfold NV, clV in *. lia.
Qed.
Section VL.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Definition vTl : tailT := TV p (2 * Lp p - 1).
Lemma VlifeC L0 g r :
  CBr (base L0 2) [3] Y (tc vTl *> [S0]^^(NV p + g) *> r) -[tm]->* CHr L0 (dstkV p) WdV ([S0]^^g *> r).
Proof.
  pose proof (cV_eq p Hp) as Hc. rewrite <- EY in Hc.
  unfold NV. rewrite <- Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base L0 2) Y _ _ _ _ ([S0]^^(DV p + g) *> r) Hc)|].
  exact (Vdesc p Hp L0 g r).
Qed.
Definition fzW (r : side) : side := [S1]^^7 *> rs (T1 :: Y) (tc vTl *> r).
Definition fbehindV (g : nat) (r : side) : side := trainR (dts p) (Dv *> [S0]^^g *> r).
Lemma Vlife_tok t L K g r : 2 <= t ->
  CBr (base (ls L (t :: K)) 2) [3] Y (tc vTl *> [S0]^^(NV p + g) *> r) -[tm]->* CHr L (dstkV p ++ t :: K) WdV ([S0]^^g *> r).
Proof.
  intro Ht. eapply evstep_trans; [apply VlifeC|]. unfold CHr. rewrite lin3d26_debris.ls_app'. apply evstep_refl.
Qed.
Lemma sPO_WdV : sPO WdV.
Proof. eexists. right. reflexivity. Qed.
Lemma life_walkV D l m g r : D <> [] ->
  CBr (base l m) (stk D) [] ([S0] *> fzW ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [1]))) ([S0]^^(6 * Lp p) *> fbehindV g r).
Proof.
  intro HD. unfold fzW.
  eapply evstep_trans; [apply contact7|].
  eapply evstep_trans; [apply (Vlife_tok 3); lia|].
  assert (HW : walk (dstkV p ++ 3 :: stk D) WdV = Some (enc (inc_head (D ++ [1])) ++ wtlV p)).
  { rewrite walk_app, (walk_dstkV p Hp). change (3 :: stk D) with ((1 + 2) :: stk D). rewrite <- stk_snoc.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW sPO_WdV)|].
  unfold cfgR, CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
Lemma life_walk0V D l m g r : D <> [] ->
  CBr (base l m) (stk D) [] (fzW ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [0]))) ([S0]^^(6 * Lp p) *> fbehindV g r).
Proof.
  intro HD. unfold fzW.
  eapply evstep_trans; [apply contact7z|].
  eapply evstep_trans; [apply (Vlife_tok 2); lia|].
  assert (HW : walk (dstkV p ++ 2 :: stk D) WdV = Some (enc (inc_head (D ++ [0])) ++ wtlV p)).
  { rewrite walk_app, (walk_dstkV p Hp). change (2 :: stk D) with ((0 + 2) :: stk D). rewrite <- stk_snoc.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW sPO_WdV)|].
  unfold cfgR, CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
End VL.
Lemma fzV_fzW p : 1 <= p -> exists Y, Tp :: T1 :: Y = XV p (2 * Lp p - 1) /\ forall r, lin3e52_even.fzV (S p) r = fzW p Y r.
Proof.
  intro Hp. destruct (fzV_split p Hp) as (Y & E1 & E2 & E3). exists Y. split; [exact E2|].
  intro r. unfold lin3e52_even.fzV, fzW, vTl. rewrite E1, E3. reflexivity.
Qed.
Definition cV2 (q : nat) : nat := match roundT (XV q (2 * Lp q - 2)) (TV q (2 * Lp q - 2)) with Some (_, _, c) => c | None => 0 end.
Lemma cV2_eq q : 1 <= q -> roundT (XV q (2 * Lp q - 2)) (TV q (2 * Lp q - 2)) = Some (XV q (2 * Lp q - 3), TV q (2 * Lp q - 3), cV2 q).
Proof.
  intro Hq. pose proof (Lp_ge5 q Hq) as HL. destruct (conjVO q (2 * Lp q - 2) Hq ltac:(lia)) as [c Hc].
  replace (2 * Lp q - 2 - 1) with (2 * Lp q - 3) in Hc by lia. unfold cV2, XV, TV. rewrite Hc. reflexivity.
Qed.
Definition bV2 (q : nat) : nat := usedF (FVO (S q)) (2 * Lp (S q) - 3) (2 * Lp (S q) - 3) + usedEnd (FVO (S q)) + cV q.
Definition NV2 (p : nat) : nat := cV2 p + bV2 (p - 1) + DV (p - 1).
Definition vT2 (p : nat) : tailT := TV p (2 * Lp p - 2).
Lemma VlifeC2 p Y : 2 <= p -> Tp :: T1 :: Y = XV p (2 * Lp p - 2) -> forall L0 g r,
  CBr (base L0 2) [3] Y (tc (vT2 p) *> [S0]^^(NV2 p + g) *> r) -[tm]->* CHr L0 (dstkV (p - 1) ++ [2; 6 * Lp p - 1]) WdV ([S0]^^g *> r).
Proof.
  intros Hp EY L0 g r. destruct p as [|q]; [lia|]. assert (Hq : 1 <= q) by lia.
  replace (S q - 1) with q by lia. unfold NV2, vT2. replace (S q - 1) with q by lia.
  pose proof (Lp_ge5 (S q) ltac:(lia)) as HL.
  pose proof (cV2_eq (S q) ltac:(lia)) as Hc. rewrite <- EY in Hc.
  rewrite <- !Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base L0 2) Y _ _ _ _ ([S0]^^(bV2 q + (DV q + g)) *> r) Hc)|].
  pose proof (fstepV q (2 * Lp (S q) - 3) 2 (bV2 q + (DV q + g)) L0 r _ _ (cV q) Hq ltac:(lia) (cV_eq q Hq) ltac:(unfold bV2; lia)) as R1.
  eapply evstep_trans; [exact R1|].
  replace (bV2 q + (DV q + g) - (usedF (FVO (S q)) (2 * Lp (S q) - 3) (2 * Lp (S q) - 3) + usedEnd (FVO (S q)) + cV q)) with (DV q + g) by (unfold bV2; lia).
  eapply evstep_trans; [exact (Vdesc q Hq _ g r)|].
  unfold lin3w_wipe.CHr, CHr. rewrite lin3d26_debris.ls_app'.
  replace (6 + 3 * (2 * Lp (S q) - 3) + 2) with (6 * Lp (S q) - 1) by lia. apply evstep_refl.
Qed.
Lemma level_costV_s q s : 1 <= q -> s <= 2 * Lp (S q) ->
  usedF (FVO (S q)) s s + usedEnd (FVO (S q)) + cV q + clV (S q) s = 3 * s + 12 + clV q (2 * Lp q - 2).
Proof.
  intros Hq Hs.
  assert (HF : famOK (FVO (S q))) by (cbn; lia).
  pose proof (usedF_eq (FVO (S q)) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd] in U.
  destruct (phiF_end (FVO (S q)) HF) as [c0 Hc0].
  pose proof (roundT_c _ _ _ _ _ Hc0) as UE. fold (usedEnd (FVO (S q))) in UE.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C2. cbn [phiF] in C2.
  destruct (vshed_out_split q Hq) as (Y & HY1 & HY2 & HY3).
  rewrite HY1, HY3 in C2.
  pose proof (roundT_cells _ _ _ _ _ (cV_eq q Hq)) as C1. rewrite <- HY2 in C1.
  cbn [rl rtl] in C1, C2.
  unfold clV, XV, TV in *. rewrite <- UE. lia.
Qed.
Theorem NV2_closed p : 2 <= p -> NV2 p + clV p (2 * Lp p - 2) = 8 * Lp p + 4 * p + 5.
Proof.
  intro Hp. destruct p as [|q]; [lia|]. assert (Hq : 1 <= q) by lia. unfold NV2. replace (S q - 1) with q by lia.
  pose proof (Lp_ge5 (S q) ltac:(lia)) as HL.
  pose proof (roundT_cells _ _ _ _ _ (cV2_eq (S q) ltac:(lia))) as C0.
  pose proof (level_costV_s q (2 * Lp (S q) - 3) Hq ltac:(lia)) as LC.
  pose proof (DV_closed q Hq) as D. unfold bV2, clV in *. cbn [Lp] in *. lia.
Qed.
Section VL2.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 2 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 2).
Lemma life_walk2V D l m g r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) (tc (vT2 p) *> [S0]^^(NV2 p + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(6 * Lp p - 3) *> trainR (dts p) (Dv *> [S0]^^g *> r)).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  eapply evstep_trans; [apply wake1_r|].
  eapply evstep_trans; [exact (VlifeC2 p Y Hp EY (ls (base l m) (stk D)) g r)|].
  pose proof (Lp_ge5 p ltac:(lia)) as HL.
  assert (ELp : Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
  assert (HW : walk ((dstkV (p - 1) ++ [2; 6 * Lp p - 1]) ++ stk D) WdV = Some (enc (inc_head D) ++ repeat Tp (6 * Lp p - 4) ++ T1 :: T0 :: wtlV (p - 1))).
  { rewrite <- app_assoc, walk_app, (walk_dstkV (p - 1)) by lia.
    replace (6 * Lp p - 1) with (S (S (S (6 * Lp p - 4)))) by lia.
    cbn [app walk nz andb Nat.leb]. unfold wstep. cbn [Nat.sub repeat app tl0 nz andb Nat.leb walk].
    rewrite walk_stk by (try exact HD; reflexivity). cbn [tl0 repeat app]. reflexivity. }
  assert (EC : CHr (ls (base l m) (stk D)) (dstkV (p - 1) ++ [2; 6 * Lp p - 1]) WdV ([S0]^^g *> r)
               = CHr (base l m) ((dstkV (p - 1) ++ [2; 6 * Lp p - 1]) ++ stk D) WdV ([S0]^^g *> r)).
  { unfold CHr. rewrite (lin3d26_debris.ls_app' (base l m) (dstkV (p - 1) ++ [2; 6 * Lp p - 1]) (stk D)). reflexivity. }
  rewrite EC.
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW sPO_WdV)|].
  unfold cfgR, CHr. rewrite rs_app, rs_repP. cbn [rs rc]. rewrite (rs_wtlV (p - 1)) by lia.
  assert (ET : forall X : side, [S0]^^(6 * Lp p - 4) *> [S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp (p - 1)) *> trainR (dts (p - 1)) X =
                               [S0]^^(6 * Lp p - 3) *> trainR (dts p) X).
  { intro X. clear EY EC HW. destruct p as [|p']; [lia|]. replace (S p' - 1) with p' in * by lia. cbn [dts trainR].
    change ([S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp p') *> trainR (dts p') X)
      with (S0 >> mk6 *> [S0]^^(6 * Lp p') *> trainR (dts p') X).
    rewrite zeros_S. replace (S (6 * Lp (S p') - 4)) with (6 * Lp (S p') - 3) by lia. reflexivity. }
  rewrite ET. apply evstep_refl.
Qed.
Definition fzW2 (r : side) : side := lin3e107_frzv.fzV Y (tc (vT2 p) *> r).
Lemma wake_touchV g D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (tc (vT2 p) *> [S0]^^(NV2 p + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p - 3) *> fbehindV p g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (life_walk2V (1 :: rev K3) l (3 + n) g r); discriminate|].
  apply evstep_refl.
Qed.
End VL2.
Lemma fzV_fzW2 p : 2 <= p -> exists Y, Tp :: T1 :: Y = XV p (2 * Lp p - 2) /\ forall r, lin3e52_even.fzV (S (S p)) r = fzW2 p Y r.
Proof.
  intro Hp. destruct p as [|q]; [lia|]. assert (Hq : 1 <= q) by lia.
  pose proof (Lp_ge5 q Hq) as H5. pose proof (Lp_ge5 (S q) ltac:(lia)) as H5'.
  assert (EB : blk (S (S (S q))) (Lp (S (S (S q))) - 1) = pA :: pA :: blk (S q) (Lp (S q) - 3)).
  { cbn [Lp]. rewrite (blkS_A (S (S q))) by (cbn [Lp]; lia). f_equal.
    replace (4 * (4 * (4 * Lp q + 1) + 1) + 1 - 1 - 3 * Lp (S (S q)) - 2) with (Lp (S (S q)) - 2) by (cbn [Lp]; lia).
    cbn [Lp]. rewrite (blkS_A (S q)) by (cbn [Lp]; lia). f_equal. f_equal. cbn [Lp]. lia. }
  destruct (blk_split (S q) (Lp (S q) - 3) ltac:(lia)) as (w & x & Hw).
  exists (T0 :: enc (dg w ++ [phi_ x])).
  split.
  - unfold XV, phiVO, phiVO_hw. cbn [fst snd].
    replace (2 * Lp (S q) - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp (S q) - 2 <=? Lp (S q)) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp (S q) - 2 - Lp (S q) - 1) with (Lp (S q) - 3) by lia.
    cbn [fst snd]. rewrite Hw. unfold vbody. rewrite removelast_snoc, last_snoc. reflexivity.
  - intro r. unfold lin3e52_even.fzV, fzVw, fzW2, lin3e107_frzv.fzV, vT2, TV, phiVO, phiVO_hw. rewrite EB, Hw.
    replace (2 * Lp (S q) - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp (S q) - 2 <=? Lp (S q)) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp (S q) - 2 - Lp (S q) - 1) with (Lp (S q) - 3) by lia.
    cbn [fst snd]. rewrite Hw.
    replace (pA :: pA :: w ++ [x]) with ((pA :: pA :: w) ++ [x]) by reflexivity.
    unfold vtail. rewrite removelast_snoc, !last_snoc. reflexivity.
Qed.
End lin3e133_vlife.

Module lin3e201_budget.
Import lin3e126_frz2 lin3e126_foldz.
Local Open Scope Z_scope.
Lemma cube t : 20<=t ->
 1000000*((t+1)*(t+1)*(t+1)) <= 4*(1000000*(t*t*t)).
Proof.
 intro H. assert (A:20*t<=t*t) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (B:20*(t*t)<=t*t*t) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 replace ((t+1)*(t+1)*(t+1)) with (t*t*t+3*(t*t)+3*t+1) by ring. lia.
Qed.
Lemma pow_lower t : (20<=t)%nat ->
 1000000*(Z.of_nat t*Z.of_nat t*Z.of_nat t)<=4^Z.of_nat t.
Proof.
 induction 1;[vm_compute;discriminate|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. apply Z.le_trans with
 (4*(1000000*(Z.of_nat m*Z.of_nat m*Z.of_nat m)));[apply cube|];lia.
Qed.
Definition debit q := (4*(mk2 (2*q+1) q+1)+32*q+46)%nat.
Lemma cost_upper t : (20<=t)%nat -> Z.of_nat (debit (4*t+7)) <= 4^Z.of_nat t.
Proof.
 intro H. apply Z.le_trans with (1000000*(Z.of_nat t*Z.of_nat t*Z.of_nat t));[|now apply pow_lower].
 unfold debit. repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul.
 rewrite <- mk2_Z. repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul.
 set (z:=Z.of_nat t).
 assert (A:20*z<=z*z) by (apply Z.mul_le_mono_nonneg_r;unfold z;lia).
 assert (B:20*(z*z)<=z*z*z) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;unfold z in *;lia).
 unfold mk2Z. change (Z.of_nat 4) with 4. change (Z.of_nat 1) with 1.
 change (Z.of_nat 2) with 2. change (Z.of_nat 7) with 7.
 change (Z.of_nat 32) with 32. change (Z.of_nat 46) with 46.
 ring_simplify. unfold z in *. lia.
Qed.
End lin3e201_budget.

Module lin3e201_law.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e51_blife lin3e51_wakef lin3e90_inv
 lin3e126_foldz lin3e201_budget lin3e201_wake lin3e201_absorb.
Definition front t := 3*t+7.
Definition needed t := N.to_nat (bneedG (front t)).
Lemma layout t : 20<=t ->
 let p:=front t in let j:=p-1 in
 debit (4*t+7)<=6*Lp j /\
 exists Y, Tp :: T1 :: Y = enc (phiO j (2 * Lp j - 2)) /\ fzr p = T0 :: T1 :: Y /\
 needed t + rl (Tp :: T1 :: Y) = 8 * Lp j + 4 * j + 9.
Proof.
 intros H p j. pose proof (cost_upper t H) as A.
 pose proof (lin3k_phi.Lp_Z j) as L.
 assert (J: (4^Z.of_nat t <= 4^Z.of_nat (S j))%Z) by
  (apply Z.pow_le_mono_r;unfold j,p,front;lia).
 pose proof (Lp_pos j). assert (C:debit (4*t+7)<=6*Lp j) by lia.
 split; [exact C|]. destruct (bchkG_ok p (bneedG p)) as (_ & _ & _ & E);[|exact E].
 unfold bchkG. rewrite Bool.andb_true_iff, Bool.andb_true_iff, Nat.leb_le, !N.leb_le.
 rewrite fzcl_eq,fzr_eq,lin3e0_fastphi.LpF_eq,LpN_eq.
 pose proof (clO_le p (2*Lp p-1)) as U. unfold clO in U.
 fold j. unfold debit in C. unfold j,p,front in *. lia.
Qed.
Definition received t X h Z c :=
 h=0 /\ okG Z /\ (1<=idx Z)%N /\ length Z=S (4*t+7) /\
 (Eh [h] Z + Z.of_nat c = 4*(Ew X-2)+2)%Z /\ c+6<=debit (4*t+7).
Theorem frozen_two t X g : 20<=t -> length X=4*t+7 ->
 (100*4^Z.of_nat t<Ew X)%Z ->
 exists h Z k c, received t X h Z c /\
  forall l n r,
  cfgR l n (regP [0] X) (tc t1 *> [S0]^^2 *> fzB (front t) ([S1] *> [S0]^^(needed t+g) *> r)) -[tm]->*
  cfgR l (3*k+n) (regP [h] Z) (tc tE *> [S0]^^(6*Lp (front t-1)-3-c) *> back1 (front t-1) g r).
Proof.
 intros H L V. destruct (layout _ H) as (C & Y & E & F & D).
 pose proof (cost_upper _ H) as A. rewrite <- L in A,C. unfold debit in A,C.
 pose proof (p4pos (length X)).
 destruct (absorb1 (front t-1) Y ltac:(unfold front;(clear - H;lia)) E (needed t) g D 0 X
   ltac:(clear;lia) ltac:(intro J;rewrite J in L;cbn [length] in L;(clear - L;lia))
   ltac:(clear - A H L V;lia) ltac:(clear - A H L V;lia) ltac:(clear - C;lia)) as (h & Z & k & c & B & O & I & M & V1 & W & R).
 exists h,Z,k,c. split.
 - unfold received,debit. rewrite <- L. split; [|split; [exact O|]].
   + pose proof (Ew_ub Z) as T. unfold Eh in V1. cbn [hv] in V1. destruct h as [|[|h]];try lia.
   + split; [exact I|]. split; [exact M|]. unfold Eh in V1 |- *. cbn [hv] in V1 |- *. clear - V1 W. split;lia.
 - unfold fzB. rewrite F. exact R.
Qed.
End lin3e201_law.

Module lin3e203_train.
Import lin3r_rules lin3t_round lin3d25_train lin3d28_dd lin3e17_any lin3e48_abse lin3e82_word lin3e86_obj lin3e88_pure lin3e51_wake lin3e90_inv
 lin3e93_sweep lin3e98_train lin3e121_law lin3e201_wake lin3e12_place lin3e17_val.
Lemma train_id p g r : 1<=p ->
 back1 p g r = trainR (map N.to_nat (dtsN p)) (Dd *> [S0]^^g *> r).
Proof.
 unfold back1. rewrite dts_dtsN. induction p;intro H;[lia|].
 destruct p;[reflexivity|]. rewrite dtr_S. cbn [dts trainR]. rewrite IHp by lia. reflexivity.
Qed.
Definition active q w V := length w=q /\ (Ew w=V)%Z.
Definition outval w G p := (64*absI (Ew w-Z.of_nat G) (dtsN p)+80)%Z.
Lemma raw_finish Y b : Y<>[] -> (b mod 4<=2)%N -> (1<=Ew Y-Z.of_N b)%Z ->
 exists W j, active (length Y+3) W (64*(Ew Y-Z.of_N b)+80)%Z /\
 forall l n rr, cfgR l n (regP [0] Y) (tc tE *> [S0]^^(N.to_nat b) *> Dd *> rr) -[tm]->*
 cfgK KV [0] W l (3*j+n) rr.
Proof.
 intros H M P.
 destruct (jumpE [0] ltac:(repeat constructor) tE (or_introl eq_refl) Y b H ltac:(lia))
  as (X & j & L & E & _ & J).
 set (d:=N.to_nat (b mod 4)).
 assert (D:(Ew X=Ew Y-Z.of_N b+Z.of_nat d)%Z) by (unfold d;lia).
 assert (A: d<3) by (unfold d;lia).
 assert (B: exists S, pureO ODd d=Some (S,true) /\ length S=3 /\
  (Eh [0%nat] (X++S)=64*(Ew Y-Z.of_N b)+80)%Z).
 { destruct d as [|[|[|d]]]; [| | |(clear - A;lia)]; eexists; (split;[reflexivity|]);(split;[reflexivity|]);
   rewrite Eh_app3;unfold Eh;cbn [edg hv];(clear - A D E;lia). }
 destruct B as (S & O & LS & V).
 exists (X++S),j. split.
 - split;[rewrite length_app,L,LS;reflexivity|]. unfold Eh in V. cbn [hv] in V. lia.
 - intros l n rr. pose proof (J l n (Dd *> rr)) as R. fold d in R.
   unfold regU in R. exact (eq_rect _ (fun c => _ -[tm]->* c) R _ (pure_end [0] X d ODd S true l (3*j+n) rr O)).
Qed.
Definition ok_train w G p :=
 w<>[] /\ 1<=p /\ G mod 4<=2 /\
 (4^Z.of_nat p+12*Z.of_nat (length w+p+3)<=Ew w-Z.of_nat G)%Z.
Theorem across_train w G p : ok_train w G p ->
 exists W j, active (length w+p+3) W (outval w G p) /\
 (12*Z.of_nat (length w+p+3)<=outval w G p)%Z /\
 forall l n g r, cfgR l n (regP [0] w) (tc tE *> [S0]^^G *> back1 p g r) -[tm]->*
 cfgK KV [0] W l (3*j+n) ([S0]^^g *> r).
Proof.
 intros (H & P & M & V).
 destruct (AnyE_dts2 p (Ew w-Z.of_N (N.of_nat G)) (N.of_nat G) (12*Z.of_nat (length w+p+3))
  ltac:(change (N.of_nat G mod N.of_nat 4<=2)%N;rewrite <- Nat2N.inj_mod;lia) ltac:(lia) ltac:(lia)) as (A & B & C).
 destruct (abs_anyE [0] ltac:(repeat constructor) (dtsN p) _ _ H A) as (Y & a & L & E & R).
 rewrite dtsN_length in L.
 destruct (raw_finish Y _ ltac:(intro J;rewrite J in L;cbn [length] in L;lia) C ltac:(lia))
   as (W & b & [LW EW] & T).
 rewrite Nat2N.id in R. rewrite nat_N_Z in E,B.
 exists W,(b+a). split;[split;unfold outval;lia|]. split; [unfold outval;(clear - B L;lia)|].
 intros l n g r. rewrite train_id by lia.
 eapply evstep_trans;[apply R|].
 replace (3*(b+a)+n) with (3*b+(3*a+n)) by (clear;lia). apply T.
Qed.
End lin3e203_train.

Module lin3e203_ret.
Import lin3k_phi lin3d25_train lin3e17_any lin3e51_wake lin3e93_sweep lin3e136_gap lin3e203_train lin3e126_dv.
Definition power q := (4^Z.of_nat (q+3))%Z.
Lemma covers q W V g : 2<=q -> active q W V -> (power q<=Z.of_nat g)%Z ->
 12*q<=g /\ (0<=gdead q (V-Z.of_nat g))%Z.
Proof.
 intros H (L & E) A.
 pose proof (Ew_ub W) as B. rewrite L,E in B.
 pose proof (lin3k_phi.Lp_Z (q-1)) as K. replace (S (q-1)) with q in K by lia.
 assert (D:(1+3*Z.of_nat q<=4^Z.of_nat q)%Z).
 { clear. induction q;[cbn;lia|]. rewrite p4S,Nat2Z.inj_succ. lia. }
 unfold power in A. rewrite Nat2Z.inj_add,Z.pow_add_r in A by lia.
 change (4^Z.of_nat 3)%Z with 64%Z in A.
 unfold gdead. rewrite p4_eq. rewrite p4S in B |- *. lia.
Qed.
Definition remains q V g := Z.to_nat (gdead q (V-Z.of_nat g)).
Definition end_train q h r :=
 [S0]^^(6*Lp (q-1)) *> trainR (dts (q-1)) (Dv *> [S0]^^h *> r).
End lin3e203_ret.

Module lin3e203_parent.
Import Individual62 lin3e201_law lin3e203_ret.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sizeV t := 7*t+17.
Definition roomV t g := (power (sizeV t)<=Z.of_nat (g-needed t))%Z.
End lin3e203_parent.

Module lin3e402_gate.
Import lin3e82_word lin3e126_foldz lin3e93_sweep.
Local Open Scope N_scope. Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition oneEnd y t := -8*t+8+16*p4 y.
Definition evenEnd y t := -8*t-16+32*p4 y.
Lemma one_gate y t g :
 let n:=Z.of_nat y in let h:=Z.of_N g in
 1<=n -> 4*(mdvZ n+1)+32*n+80<=h ->
 bres t=2%nat -> 2*h<=t -> t+2*h<=2*p4 y ->
 vendV (K1,[],y,t) g = Some (K1,[0%nat],S y,oneEnd y t-h) /\
 12*Z.of_nat (S y)<=oneEnd y t-h.
Proof.
 intros n h N0 Size Mod Low Top.
 assert (M:0<=mdvZ n) by (unfold mdvZ;nia).
 unfold oneEnd,vendV,lval. cbv zeta. cbn [hv]. rewrite Mod.
 change (Z.of_nat 2) with 2. fold n h.
 repeat match goal with |- context[(?x <=? ?z)%Z] =>
   rewrite (proj2 (Z.leb_le x z) ltac:(lia)) end.
 split;[reflexivity|unfold n in *;lia].
Qed.
Lemma even_gate y t g :
 let n:=Z.of_nat y in let h:=Z.of_N g in
 1<=n -> 4*(mdeZ n+1)+32*n+80<=h ->
 bres t=2%nat -> 2*h<=t -> t+2*h<=4*p4 y ->
 vendV (KE,[0%nat],y,t) g = Some (KE,[],S (S y),evenEnd y t-h) /\
 12*Z.of_nat (S (S y))<=evenEnd y t-h.
Proof.
 intros n h N0 Size Mod Low Top.
 assert (M:0<=mdeZ n) by (unfold mdeZ;nia).
 unfold evenEnd,vendV,lval. cbv zeta. cbn [hv]. rewrite Mod.
 change (Z.of_nat 2) with 2. change (Z.of_nat 0) with 0. fold n h.
 repeat match goal with |- context[(?x <=? ?z)%Z] =>
   rewrite (proj2 (Z.leb_le x z) ltac:(lia)) end.
 split;[reflexivity|unfold n in *;lia].
Qed.
End lin3e402_gate.
