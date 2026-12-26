From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma Eh_S Hd X Z : length Z = S (length X) -> (Eh Hd Z - 4 * Eh Hd X = Ew Z - 4 * Ew X)%Z.
Proof. intro L. unfold Eh. rewrite L, (p4S (S (length X))). lia. Qed.
Lemma Eh_same Hd X Z : length Z = length X -> (Eh Hd Z - Eh Hd X = Ew Z - Ew X)%Z.
Proof. intro L. unfold Eh. rewrite L. lia. Qed.
Lemma preP_law Hd X T : hok Hd = true -> (0 <= Ew X)%Z ->
  exists j K2 D',
    AK (0 :: K2) /\ (2 * fst (st (0%nat :: K2)) = Ew X)%Z /\ (2 * snd (st (0%nat :: K2)) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z /\
    length K2 = 2 * length X /\ potD 1 (rev (0 :: K2)) <= length X /\
    sweepE [3] (enc (Hd ++ D')) = End (stkL (0 :: K2 ++ rev Hd)) /\
    forall l n r, cfgR l n (regP Hd X) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: Hd ++ D')) (tc T *> r).
Proof.
  intros HH HE. pose proof (hok_le Hd HH) as H0.
  assert (Hne : dg X ++ [0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT Hd (length X) (dg X ++ [0]) (potD_dg0 X) (Inv_dg0 X HE) Hne)
    as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_last Hd _ _ _ P0 (dg X) eq_refl) as (B' & EB).
  assert (E' : dsc [] (Hd ++ D') = DEnd (K1 ++ rev Hd)) by (rewrite (dsc_push Hd H0 [] D'), app_nil_r; exact P5).
  assert (LD : length D' = 2 * length X + 1) by (rewrite P3, length_app, dg_len; cbn [length]; lia).
  destruct K1 as [|k K2]; [cbn [length] in P8; lia|].
  assert (k = 0).
  { rewrite EB, app_assoc in E'. destruct (dsc_end0 _ _ _ E') as (K' & EK). cbn [app] in EK. congruence. }
  subst k. destruct (fin_dg0 X) as [F1 F2]. rewrite <- P2, <- P7 in F1, F2.
  exists j, K2, D'. split; [exact P6|]. split; [exact F1|]. split; [exact F2|]. split; [cbn [length] in P8; lia|].
  split; [pose proof (potD_dg0 X); lia|]. split; [exact (sweep_end _ _ E')|].
  intros l n r. exact (tch_P Hd T H0 _ _ _ P0 l n r).
Qed.
Lemma plo_le y : plo y <= 2. Proof. destruct y; cbn; lia. Qed.
Lemma preV_law Hd X g : hok Hd = true -> X <> [] -> (0 <= Ew X)%Z -> 1 <= g <= 3 ->
  exists j l K1c B' lo', l <= 1 /\
    AK (0 :: l :: K1c) /\ (2 * fst (st (0%nat :: l :: K1c)) = Ew X)%Z /\
    (2 * snd (st (0%nat :: l :: K1c)) = 4 * 4 ^ Z.of_nat (length X) - 2 - Ew X)%Z /\
    length K1c + 1 = 2 * length X /\ potD 1 (rev (0 :: l :: K1c)) <= length X /\
    mcontact (enc (2 :: Hd ++ B')) (tailOf lo') g = Some (enc (2 :: Hd ++ rev K1c ++ vdg l g), vT g, vc g) /\
    forall l0 n r, cfgR l0 n (regV Hd X) (tc (vtail X) *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: Hd ++ B')) (tc (tailOf lo') *> r).
Proof.
  intros HH HX HE Hg. pose proof (hok_le Hd HH) as H0. destruct (snoc_ex X HX) as (u & y & EX).
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  assert (Hne : dg X ++ [0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT Hd (length X) (dg X ++ [0]) (potD_dg0 X) (Inv_dg0 X HE) Hne)
    as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V Hd H0 _ _ _ P0 _ _ ED (plo_le y)) as (B' & lo' & EB & Hl' & R).
  assert (E' : dsc [] ((Hd ++ B') ++ [lo'; 0]) = DEnd (K1 ++ rev Hd)).
  { rewrite <- app_assoc, <- EB, (dsc_push Hd H0 [] D'), app_nil_r. exact P5. }
  assert (LD : length D' = 2 * length X + 1) by (rewrite P3, length_app, dg_len; cbn [length]; lia).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (vend _ _ _ g Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  destruct K1 as [|k [|k2 K1c]]; [cbn [length] in P8; lia|cbn [length] in P8; lia|].
  cbn [app] in EK. injection EK as -> -> EK.
  destruct (fin_dg0 X) as [F1 F2]. rewrite <- P2, <- P7 in F1, F2.
  exists j, l, K1c, B', lo'. split; [exact Hl|]. split; [exact P6|]. split; [exact F1|]. split; [exact F2|].
  split; [cbn [length] in P8; lia|]. split; [pose proof (potD_dg0 X); lia|]. split.
  - change (enc (2 :: Hd ++ B')) with (Tp :: T1 :: enc (Hd ++ B')). cbn [mcontact]. rewrite HS, HM, (v2W_walk l g Kc Hl Hg).
    rewrite <- EK, rev_app_distr, rev_involutive, <- app_assoc. reflexivity.
  - intros l0 n r. specialize (R l0 n r). rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc. exact R.
Qed.
Lemma dn_tEg3 X : (2 <= Ew X)%Z ->
  Inv (dg X ++ [0; 3; 0]) /\ (2 * fs (dg X ++ [0; 3; 0]%nat) = 4 * Ew X - 8)%Z /\ potD 1 (dg X ++ [0; 3; 0]) <= length X + 2.
Proof.
  intro HE. destruct (fin_dg0 X) as [F1 F2]. pose proof (Inv_dg0 X ltac:(lia)) as HI. pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  change (dg X ++ [0; 3; 0]) with (dg X ++ [0] ++ [3; 0]). rewrite app_assoc. unfold Inv, fs, fin in *.
  rewrite stD_app. destruct (stD (0, 0)%Z (dg X ++ [0])) as [s t] eqn:ES. cbn [fst snd] in *. split; [|split].
  - apply AD_app. split; [exact HI|]. rewrite ES. cbn [AD]. unfold step, hf. cbn [fst snd Nat.div2]. repeat split; lia.
  - cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite <- app_assoc. pose proof (potD_dg X 1 [0; 3; 0] ltac:(discriminate) eq_refl) as H.
    cbn [app potD length Nat.even Nat.sub] in *. lia.
Qed.
Lemma dn_t1g1 K2 : AK (0 :: K2) -> (3 <= snd (st (0%nat :: K2)))%Z -> (-2 <= fst (st (0%nat :: K2)))%Z ->
  Inv (rev K2 ++ [2; 0; 0]) /\ fs (rev K2 ++ [2; 0; 0]) = (4 * fst (st (0%nat :: K2)) + 10)%Z /\
  potD 1 (rev K2 ++ [2; 0; 0]) = potD 1 (rev (0 :: K2)) + 2 * S (length K2).
Proof.
  cbn [AK st]. intros [_ HA]. destruct (st K2) as [s t] eqn:ES. unfold step. cbn [fst snd]. intros H1 H2.
  assert (HJ : J K2 [2; 0; 0]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step, hf. cbn [fst snd Nat.div2]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite pot_zip1. cbn [length Nat.even potD Nat.sub]. lia.
Qed.
Lemma dn_t1g3 b K3 : AK (0 :: b :: K3) -> (4 <= fst (st (0%nat :: b :: K3)))%Z -> (1 <= snd (st (0%nat :: b :: K3)))%Z ->
  Inv (rev (S b :: K3) ++ [3; 0; 0]) /\ fs (rev (S b :: K3) ++ [3; 0; 0]) = (4 * fst (st (0%nat :: b :: K3)) + 6)%Z /\
  potD 1 (rev (S b :: K3) ++ [3; 0; 0]) <= potD 1 (rev (0 :: b :: K3)) + 1 + 4 * (length K3 + 2).
Proof.
  cbn [AK st]. intros (_ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2.
  pose proof (hf_spec b). pose proof (hf_spec (S b)).
  assert (HJ : J (S b :: K3) [3; 0; 0]).
  { split; [cbn [AK]; rewrite ES; cbn [fst]; split; [lia|exact HA]|]. cbn [st]. rewrite ES. cbn [AD]. unfold step, hf.
    cbn [fst snd Nat.div2]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2. cbn [st]. rewrite ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite pot_zip1. cbn [length Nat.even potD potK negb Nat.sub]. lia.
Qed.
Lemma dn_v23 l K1c e : l <= 1 -> 5 <= e <= 6 -> AK (0 :: l :: K1c) -> (14 <= fst (st (0%nat :: l :: K1c)))%Z -> (1 <= snd (st (0%nat :: l :: K1c)))%Z ->
  Inv (rev K1c ++ [l + e; 0]) /\ fs (rev K1c ++ [l + e; 0]) = (fst (st (0%nat :: l :: K1c)) - 2 * Z.of_nat e)%Z /\
  potD 1 (rev K1c ++ [l + e; 0]) <= potD 1 (rev (0 :: l :: K1c)) + e.
Proof.
  intros Hl He. cbn [AK st]. intros (_ & _ & HA). destruct (st K1c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2.
  pose proof (hf_spec (l + e)).
  assert (HJ : J K1c [l + e; 0]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step. change (hf 0) with 0%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite pot_zip1. cbn [length Nat.even potD potK negb]. lia.
Qed.
Theorem marker_tE_g3_law Hd X : hok Hd = true -> (4 * Z.of_nat (length X) + 8 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 3) + 4)%Z /\ c <= 16 * length X + 24 /\
    forall l n r, cfgR l n (regP Hd X) (tc tE *> [S0]^^3 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HE. destruct (dn_tEg3 X ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish tE Hd (dg X ++ [0; 3; 0]) (length X + 2) (S (length X)) (or_introl eq_refl) HH I1 I3
              ltac:(rewrite length_app, dg_len; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l n r. assert (EM : mabs (regP Hd X) tE 3 = Some (regP Hd X ++ dgt 3 ++ [T0], tE, 0, 0)) by reflexivity.
  pose proof (mabs_run _ _ _ _ _ _ _ l n ([S0]^^c *> r) EM) as RM. cbn [lpow Str_app] in RM. replace (3 * 0 + n) with n in RM by lia.
  destruct RM as [[_ E1]|[E1 _]]; [|lia]. cbn [lpow Str_app]. rewrite E1.
  replace (regP Hd X ++ dgt 3 ++ [T0]) with (enc (2 :: Hd ++ dg X ++ [0; 3; 0])); [apply R|].
  unfold regP. change (dgt 3 ++ [T0]) with (enc [3; 0]). rewrite <- enc_app. cbn [app]. rewrite <- !app_assoc. reflexivity.
Qed.
Theorem marker_t1_g1_law Hd X : hok Hd = true -> (Ew X + 8 <= 4 * 4 ^ Z.of_nat (length X))%Z -> (8 * Z.of_nat (length X) + 1 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 1) + 28)%Z /\ c <= 32 * length X + 28 /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^1 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HU HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K2 & D' & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  destruct (dn_t1g1 K2 B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish t1 Hd (rev K2 ++ [2; 0; 0]) (5 * length X + 2) (S (length X)) (or_intror eq_refl) HH I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + c). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  assert (EM : mcontact (enc (2 :: Hd ++ D')) t1 1 = Some (enc (2 :: Hd ++ rev K2 ++ [2; 0; 0]), t1, 4)).
  { change (enc (2 :: Hd ++ D')) with (Tp :: T1 :: enc (Hd ++ D')). cbn [mcontact]. rewrite B6.
    change (stkL (0 :: K2 ++ rev Hd)) with (2 :: stkL (K2 ++ rev Hd)). cbn [mend].
    rewrite (wt (K2 ++ rev Hd) 2 [T0; T0] [0; 0] t1 4 eq_refl), rev_app_distr, rev_involutive, <- app_assoc. reflexivity. }
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact (mcontact_sound _ _ _ _ _ _ l (3 * j + n) _ EM)|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
Theorem marker_t1_g3_law Hd X : hok Hd = true -> (12 * Z.of_nat (length X) + 6 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh Hd Z + Z.of_nat c = 4 * (Eh Hd X - 3) + 28)%Z /\ c <= 48 * length X + 40 /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^3 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc t1 *> r).
Proof.
  intros HH HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K2 & D' & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [cbn in HE; lia|cbn; lia]).
  destruct K2 as [|b K3]; [cbn [length] in B4; lia|]. cbn [length] in B4.
  destruct (dn_t1g3 b K3 B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finish t1 Hd (rev (S b :: K3) ++ [3; 0; 0]) (9 * length X + 5) (S (length X)) (or_intror eq_refl) HH I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + c). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_S Hd X Z A3); lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  assert (EM : mcontact (enc (2 :: Hd ++ D')) t1 3 = Some (enc (2 :: Hd ++ rev (S b :: K3) ++ [3; 0; 0]), t1, 4)).
  { change (enc (2 :: Hd ++ D')) with (Tp :: T1 :: enc (Hd ++ D')). cbn [mcontact]. rewrite B6.
    change (stkL (0 :: (b :: K3) ++ rev Hd)) with (2 :: S (S b) :: stkL (K3 ++ rev Hd)). cbn [mend].
    change (S (S (S b)) :: stkL (K3 ++ rev Hd)) with (stkL (S b :: K3 ++ rev Hd)).
    rewrite (wt (S b :: K3 ++ rev Hd) 3 [T0; T0] [0; 0] t1 4 eq_refl).
    change (S b :: K3 ++ rev Hd) with ((S b :: K3) ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- app_assoc. reflexivity. }
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact (mcontact_sound _ _ _ _ _ _ l (3 * j + n) _ EM)|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
Lemma marker_V_g23 Hd X g : hok Hd = true -> X <> [] -> 2 <= g <= 3 -> (16 * Z.of_nat (length X) + 8 * Z.of_nat g + 28 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh Hd Z + Z.of_nat c = Eh Hd X - 4 * Z.of_nat g - 8)%Z /\ c <= 16 * length X + 4 * g + 20 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^g *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HX Hg HE.
  destruct (preV_law Hd X g HH HX ltac:(lia) ltac:(lia)) as (j & l & K1c & B' & lo' & Hl & B1 & B2 & B3 & B4 & B5 & EM & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (dn_v23 l K1c (g + 3) Hl ltac:(lia) B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  assert (EV : vdg l g = [l + (g + 3); 0] /\ vT g = tE /\ vc g = 4).
  { destruct g as [|[|[|[|g]]]]; try lia; cbn [vdg vT vc]; repeat split; repeat f_equal; lia. }
  destruct EV as (EV1 & EV2 & EV3). rewrite EV1, EV2, EV3 in EM.
  destruct (finish tE Hd (rev K1c ++ [l + (g + 3); 0]) (length X + (g + 3)) (length X) (or_introl eq_refl) HH I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) LX ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + c). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_same Hd X Z A3); lia|]. split; [lia|].
  intros l0 n r. eapply evstep_trans; [apply R1|].
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) _ EM)|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply R.
Qed.
Theorem marker_V_g2_law Hd X : hok Hd = true -> X <> [] -> (16 * Z.of_nat (length X) + 44 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh Hd Z + Z.of_nat c = Eh Hd X - 2 - 14)%Z /\ c <= 16 * length X + 28 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^2 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HX HE. destruct (marker_V_g23 Hd X 2 HH HX ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
Theorem marker_V_g3_law Hd X : hok Hd = true -> X <> [] -> (16 * Z.of_nat (length X) + 52 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh Hd Z + Z.of_nat c = Eh Hd X - 3 - 17)%Z /\ c <= 16 * length X + 32 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^3 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP Hd Z) (tc tE *> r).
Proof.
  intros HH HX HE. destruct (marker_V_g23 Hd X 3 HH HX ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
