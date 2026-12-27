(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d28_to_d44_partial e12_to_e17_bval e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e90_v1.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_word lin3e88_dec lin3e90_dig
 lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Lemma preV_core D0 B lo g m : Forall (fun x => x <= 1) D0 -> lo <= 2 -> 1 <= g <= 3 -> Inv (B ++ [lo; 0]) -> potD 1 (B ++ [lo; 0]) <= m ->
  exists j l K1c B' lo', l <= 1 /\ AK (0 :: l :: K1c) /\ st (0 :: l :: K1c) = fin (B ++ [lo; 0]) /\ length K1c = length B /\
    potD 1 (rev (0 :: l :: K1c)) <= m /\
    mcontact (enc (2 :: D0 ++ B')) (tailOf lo') g = Some (enc (2 :: D0 ++ rev K1c ++ vdg l g), vT g, vc g) /\
    forall l0 n r, cfgR l0 n (enc (2 :: D0 ++ B)) (tc (tailOf lo) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: D0 ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros H0 Hlo Hg HI Hm.
  assert (Hne : B ++ [lo; 0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT D0 m (B ++ [lo; 0]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V D0 H0 _ _ _ P0 _ _ eq_refl Hlo) as (B' & lo' & EB & Hl' & R).
  assert (E' : dsc [] ((D0 ++ B') ++ [lo'; 0]) = DEnd (K1 ++ rev D0)).
  { rewrite <- app_assoc, <- EB, (dsc_push D0 H0 [] D'), app_nil_r. exact P5. }
  assert (LD : length D' = length B + 2) by (rewrite P3, length_app; cbn [length]; lia).
  destruct (vend _ _ _ g Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  destruct K1 as [|k [|k2 K1c]]; [cbn [length] in P8; lia|cbn [length] in P8; lia|].
  cbn [app] in EK. injection EK as -> -> EK.
  exists j, l, K1c, B', lo'. split; [exact Hl|]. split; [exact P6|]. split; [congruence|].
  split; [cbn [length] in P8; lia|]. split; [lia|]. split; [|exact R].
  change (enc (2 :: D0 ++ B')) with (Tp :: T1 :: enc (D0 ++ B')). cbn [mcontact]. rewrite HS, HM, (v2W_walk l g Kc Hl Hg).
  rewrite <- EK, rev_app_distr, rev_involutive, <- app_assoc. reflexivity.
Qed.
Lemma st_string X s t : (0 <= s)%Z -> (0 <= t)%Z -> (0 <= 4 * 4 ^ Z.of_nat (length X) * t + Ew X)%Z ->
  AD (s, t) (dg X ++ [0]) /\ (2 * fst (stD (s, t) (dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) * t + Ew X)%Z /\
  (2 * snd (stD (s, t) (dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) * s + 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z.
Proof.
  intros Hs Ht H. destruct (stD_dg X s t) as [A B]. pose proof (Ew_ub X) as HU. rewrite p4S in HU. pose proof (p4pos (length X)) as HP.
  rewrite stD_app. split; [apply AD_app; split; [apply AD_dg; assumption|]|].
  - destruct (stD (s, t) (dg X)) as [s' t']. cbn [AD fst snd] in *. change (hf 0) with 0%Z. split; [nia|exact I].
  - destruct (stD (s, t) (dg X)) as [s' t']. cbn [stD fst snd] in *. unfold step. cbn [fst snd]. lia.
Qed.
Lemma hd1_string h X : h <= 1 -> (0 <= Ew X)%Z ->
  Inv ([h] ++ dg X ++ [0]) /\ potD 1 ([h] ++ dg X ++ [0]) <= length X /\
  (2 * fst (fin ([h] ++ dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h) + Ew X)%Z /\
  (2 * snd (fin ([h] ++ dg X ++ [0%nat])) = 4 * 4 ^ Z.of_nat (length X) * Z.of_nat h + 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z.
Proof.
  intros Hh HE. pose proof (p4pos (length X)) as HP.
  assert (HPot : potD 1 ([h] ++ dg X ++ [0]) <= length X).
  { cbn [app]. rewrite potD_cons by (intro E; apply app_eq_nil in E; destruct E; discriminate).
    replace (length (dg X ++ [0])) with (1 + 2 * length X) by (rewrite length_app, dg_len; cbn [length]; lia).
    rewrite Nat.even_add_mul_2. cbn [Nat.even].
    pose proof (potD_dg X 2 [0] ltac:(discriminate) eq_refl) as H. cbn [potD] in H. lia. }
  destruct h as [|[|h]]; [| |lia].
  - destruct (st_string X 0 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (A & B & C).
    unfold Inv, fin. cbn [app AD stD]. change (step (0, 0)%Z 0) with (0, 1)%Z. change (hf 0) with 0%Z. cbn [fst].
    split; [split; [lia|exact A]|]. split; [exact HPot|]. change (Z.of_nat 0) with 0%Z. split; lia.
  - destruct (st_string X 1 0 ltac:(lia) ltac:(lia) ltac:(lia)) as (A & B & C).
    unfold Inv, fin. cbn [app AD stD]. change (step (0, 0)%Z 1) with (1, 0)%Z. change (hf 1) with 0%Z. cbn [fst].
    split; [split; [lia|exact A]|]. split; [exact HPot|]. change (Z.of_nat 1) with 1%Z. split; lia.
Qed.
Lemma dn_v1 l K1c P : l <= 1 -> AK (0 :: l :: K1c) -> (6 <= fst (st (0%nat :: l :: K1c)))%Z -> potD 1 (rev (0 :: l :: K1c)) <= P ->
  Inv (rev K1c ++ [l + 2]) /\ (2 * fs (rev K1c ++ [(l + 2)%nat]) = snd (st (0%nat :: l :: K1c)) + 3)%Z /\
  potD 1 (rev K1c ++ [l + 2]) <= 2 * length K1c * P + 6 * (length K1c + 1).
Proof.
  intros Hl. cbn [AK st]. intros (_ & _ & HA). destruct (st K1c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 HP.
  pose proof (hf_spec (l + 2)).
  assert (HJ : J K1c [l + 2]).
  { split; [exact HA|]. rewrite ES. cbn [AD fst]. split; [lia|exact I]. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - change (rev K1c ++ [l + 2]) with (rev ((l + 2) :: K1c)). rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length] in HP.
    pose proof (potK_exs K1c false) as Q1. pose proof (exs_potK K1c true) as Q2.
    assert (Q3 : 2 * length K1c * exs K1c <= 2 * length K1c * P) by (apply Nat.mul_le_mono_l; lia).
    nia.
Qed.
Definition mq (q : nat) : nat := 4 * q * q + 12 * q + 6.
Theorem marker_V_g1_law_hd h X : h <= 1 -> X <> [] -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mq (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1) + 4)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - 1) + 3 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mq (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^1 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [] Z) (tc t1 *> r).
Proof.
  intros Hh HX HE HS. destruct (snoc_ex X HX) as (u & y & EX).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  assert (ED : [h] ++ dg X ++ [0] = ([h] ++ dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4.
  destruct (preV_core [] ([h] ++ dg u ++ [phi_ y]) (plo y) 1 (length X) ltac:(constructor) (plo_le y) ltac:(lia) S1 S2)
    as (j & l & K1c & B' & lo' & Hl & B1 & B2 & B3 & B4 & EM & R1).
  assert (LK : length K1c = 2 * length X).
  { rewrite B3, EX, !length_app, dg_len. cbn [length]. lia. }
  rewrite <- B2 in S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (S3' : (6 <= fst (st (0%nat :: l :: K1c)))%Z) by (destruct h as [|[|h]]; [| |lia]; [change (Z.of_nat 0) with 0%Z in *|change (Z.of_nat 1) with 1%Z in *]; lia).
  destruct (dn_v1 l K1c (length X) Hl B1 S3' B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K1c ++ [l + 2]) <= mq (length X)) by (unfold mq; rewrite LK in I3; nia).
  destruct (finish t1 [] (rev K1c ++ [l + 2]) (mq (length X)) (length X) (or_intror eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; lia|]. split; [lia|].
  intros l0 n r. specialize (R1 l0 n ([S0]^^1 *> mk6 *> [S0]^^c *> r)). cbn [app] in R1.
  rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc. eapply evstep_trans; [exact R1|].
  cbn [vdg vT vc] in EM.
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^c *> r) EM) as RC. cbn [lpow Str_app] in RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l0 (3 + (3 * j + n)) r).
Qed.
End lin3e90_v1.

Module lin3e90_endd.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d28_dd lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj
 lin3e88_dec lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endw List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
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
  assert (F2 : (0 <= snd (st (0%nat :: K2)))%Z) by (h01 h; (clear - HS S2 S4;lia)).
  destruct (dn_t1Dd0 K2 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K2 ++ [0; 0; 0; 0; 2; 0]) <= md (length X)) by (unfold md; rewrite LK in I3; nia).
  destruct (finish tE [] (rev K2 ++ [0; 0; 0; 0; 2; 0]) (md (length X)) (3 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; (clear - LK;lia)) ltac:(clear;lia) ltac:(h01 h; (clear - HS I2 S4;lia))) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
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
  assert (F2 : (1 <= snd (st (0%nat :: b :: K3)))%Z) by (h01 h; (clear - HE HU S4;lia)).
  destruct (dn_t1Dd2 b K3 (length X) B1 F1 F2 B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]) <= md (length X)) by (unfold md; replace (length K3) with (2 * length X) in I3 by lia; nia).
  destruct (finish tE [] (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]) (md (length X)) (3 + length X) (or_introl eq_refl) eq_refl I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; (clear - LK;lia)) ltac:(clear;lia) ltac:(h01 h; (clear - HS I2 S4;lia))) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; (clear - A4 I2 S3 S4;lia)|]. split; [lia|].
  intros l n r. change (regP [h] X) with (enc (2 :: ([h] ++ dg X) ++ [0])). eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) (oc_t1Dd2 D' b K3 B6)) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
End lin3e90_endd.

Module lin3e90_res.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d28_dd lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj
 lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endw List Arith NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Lemma dn_v1b l K1c : (2 * snd (fin (rev K1c ++ [(l + 2)%nat])) = fst (st (0%nat :: l :: K1c)) - 4)%Z.
Proof.
  unfold fin. rewrite stD_app. assert (E : stD (0, 0)%Z (rev K1c) = st K1c).
  { clear. induction K1c as [|d K IH]; [reflexivity|]. cbn [rev st]. rewrite stD_app, IH. reflexivity. }
  rewrite E. cbn [st stD]. destruct (st K1c) as [s t]. unfold step. cbn [fst snd]. lia.
Qed.
Lemma exs_rev K : K <> [] -> exs K <= potD 1 (rev K).
Proof.
  destruct K as [|f K']; [congruence|]. intros _. rewrite pot_zip1. pose proof (exs_potK K' false). cbn [exs]. nia.
Qed.
Lemma dn_res K P : AK K -> K <> [] -> (0 <= fst (st K))%Z -> (1 <= snd (st K))%Z -> potD 1 (rev K) <= P ->
  Inv (rev K ++ [0; 2; 0]) /\ fs (rev K ++ [0; 2; 0]%nat) = (8 * snd (st K) - 2)%Z /\ potD 1 (rev K ++ [0; 2; 0]) <= 2 * length K * P + 1.
Proof.
  intros HA Hne H1 H2 HP. assert (HJ : J K [0; 2; 0]).
  { split; [exact HA|]. destruct (st K) as [s t]. cbn [AD fst snd] in *. unfold step. change (hf 0) with 0%Z. change (hf 2) with 1%Z.
    cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2. destruct (st K) as [s t]. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. cbn [length Nat.even potD Nat.sub]. rewrite ?Nat.mul_0_r.
    pose proof (potK_exs K false) as Q1. pose proof (exs_rev K Hne) as Q2.
    assert (Q3 : 2 * length K * exs K <= 2 * length K * P) by (apply Nat.mul_le_mono_l; lia). lia.
Qed.
Definition mr (q : nat) : nat := 4 * q * (4 * q * q + 12 * q) + 1.
Theorem endword_V_Dd_g1_law Hd X : hok Hd = true -> X <> [] -> (12 <= Ew X)%Z ->
  (4 * (Z.of_nat (mr (length X)) + 1) + 12 * Z.of_nat (length X) + 48 <= 4 * Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 1) - 28)%Z /\ c <= 4 * (mr (length X) + 1) + 12 * length X + 16 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^1 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HX HE HS. pose proof (hok_le Hd HH) as H0.
  destruct (preVO_law Hd X HH HX ltac:(lia)) as (j & l & K1c & B' & lo' & Ks & Hl & B1 & B2 & B3 & B4 & B5 & HSw & HO & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  assert (EM1 : ocontact (enc (2 :: Hd ++ B')) (tailOf lo') 1 ODd = Some (enc (2 :: Hd ++ rev K1c ++ [l + 2]), t1, 0, 0, Some (ODd1, 0))).
  { change (enc (2 :: Hd ++ B')) with (Tp :: T1 :: enc (Hd ++ B')). cbn [ocontact]. rewrite HSw, HO.
    destruct l as [|[|l]]; [| |lia]; cbn [d11 d011 option_map pushK Nat.add].
    - wp (@nil nat) (K1c ++ rev Hd) 2 (@nil rt) (@nil nat). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wp (@nil nat) (K1c ++ rev Hd) 3 (@nil rt) (@nil nat). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity. }
  destruct (dn_v1 l K1c (length X) Hl B1 ltac:(lia) B5) as (I1 & I2 & I3). pose proof (dn_v1b l K1c) as I4.
  assert (Hm1 : potD 1 (rev K1c ++ [l + 2]) <= 4 * length X * length X + 12 * length X) by nia.
  assert (Hne1 : rev K1c ++ [l + 2] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT Hd _ (rev K1c ++ [l + 2]) Hm1 I1 Hne1) as (j2 & D2 & K & Hj2 & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  assert (E2 : dsc [] (Hd ++ D2) = DEnd (K ++ rev Hd)) by (rewrite (dsc_push Hd H0 [] D2), app_nil_r; exact P5).
  assert (LK : length K = 2 * length X) by (rewrite P8, P3, length_app, length_rev; cbn [length]; lia).
  assert (HKne : K <> []) by (intro E; subst K; cbn in LK; lia).
  assert (EM2 : ocontact (enc (2 :: Hd ++ D2)) t1 0 ODd1 = Some (enc (2 :: Hd ++ rev K ++ [0; 2; 0]), tE, 4, 0, None)).
  { change (enc (2 :: Hd ++ D2)) with (Tp :: T1 :: enc (Hd ++ D2)). cbn [ocontact]. rewrite (sweep_end _ _ E2).
    cbn [oend o1 o1z d1z option_map pushK]. wp [0] (K ++ rev Hd) 2 [T0] [0].
    rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity. }
  rewrite P2 in P7. unfold fs in I2.
  destruct (dn_res K (4 * length X * length X + 12 * length X) P6 HKne ltac:(rewrite P7; (clear - B3 HU I2;lia)) ltac:(rewrite P7; (clear - B2 HE I4;lia)) ltac:(clear - B4 I3 P4 P9;lia)) as (J1 & J2 & J3).
  assert (Hm2 : potD 1 (rev K ++ [0; 2; 0]) <= mr (length X)) by (unfold mr; rewrite LK in J3; nia).
  destruct (finish tE Hd (rev K ++ [0; 2; 0]) (mr (length X)) (S (length X)) (or_introl eq_refl) HH J1 Hm2
              ltac:(rewrite length_app, length_rev; cbn [length]; (clear - LK;lia)) ltac:(clear - LX;lia) ltac:(rewrite J2, P7; (clear - B2 HS I4;lia))) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j2 + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); rewrite J2, P7 in A4; lia|]. split; [lia|].
  intros l0 n r. eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^(4 + cf) *> r) EM1) as RC1. cbn [after] in RC1.
  eapply evstep_trans; [apply progress_evstep; exact RC1|].
  eapply evstep_trans; [exact (tch_P Hd t1 H0 _ _ _ P0 l0 (3 + (3 * j + n)) (ocells ODd1 *> [S0]^^(4 + cf) *> r))|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l0 (3 * j2 + (3 + (3 * j + n))) ([S0]^^cf *> r) EM2) as RC2. cbn [after] in RC2.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC2|].
  replace (3 * (k + 1 + j2 + 1 + j) + n) with (3 * k + (3 + (3 * j2 + (3 + (3 * j + n))))) by lia. apply (R l0 _ r).
Qed.
End lin3e90_res.
