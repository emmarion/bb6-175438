From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e15_psi lin3e17_any lin3e82_word lin3e88_dec lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
