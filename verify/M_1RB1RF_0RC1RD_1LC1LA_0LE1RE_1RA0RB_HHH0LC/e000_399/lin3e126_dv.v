From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  assert (Hm : potD 1 (rev (S b :: K3) ++ [1; 2; 0; 0]) <= mdv (length X)) by (unfold mdv; replace (length K3) with (2 * length X) in I3 by lia; nia).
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
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(rewrite ?p4S; lia)) as (h' & Z & k & cf & Hh' & A1 & A2 & A3 & A4 & A5 & R).
  exists h', Z, (k + 1 + j), (4 + cf). split; [exact Hh'|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; rewrite ?p4S in A4; h01 h'; lia|]. split; [lia|].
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
    replace (h - 1) with 0 by lia. assert (g - 1 <= 2) by lia. nia. }
  destruct (finish tE [] (([h] ++ dg X ++ [0]) ++ [g; 1; 0]) (mde (length X)) (2 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite !length_app, dg_len; cbn [length]; lia) ltac:(lia) ltac:(h01 h; lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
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
    assert (g - 1 <= 2) by lia. nia. }
  destruct (finish2c tE ((dg X ++ [0]) ++ [g; 1; 0]) (mde (length X)) (1 + length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite !length_app, dg_len; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (h' & Z & k & c & Hh' & A1 & A2 & A3 & A4 & A5 & R).
  exists h', Z, k, c. split; [exact Hh'|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; rewrite ?p4S in A4; h01 h'; lia|]. split; [lia|].
  intros l n r. rewrite (dv_cells [] X g l n _ Hg). apply R.
Qed.
