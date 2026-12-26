From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3t_round lin3k_phi lin3c3_marker lin3d28_dd lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj lin3e88_dec lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e93_hd0.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem marker_V_g1_law_nilc X : 2 <= length X -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mq (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) + 4)%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - 1) + 3 + 2 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mq (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^1 *> mk6 *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc t1 *> r).
Proof.
  intros LX HE HS. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (snoc_ex X HX) as (u & y & EX).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4.
  destruct (preV_core [] (dg u ++ [phi_ y]) (plo y) 1 (length X) ltac:(constructor) (plo_le y) ltac:(lia) S1 S2)
    as (j & l & K1c & B' & lo' & Hl & B1 & B2 & B3 & B4 & EM & R1).
  assert (LK : length K1c + 1 = 2 * length X).
  { rewrite B3, EX, !length_app, dg_len. cbn [length]. lia. }
  rewrite <- B2 in S3, S4. pose proof (p4pos (length X)) as HP4.
  destruct (dn_v1 l K1c (length X) Hl B1 ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K1c ++ [l + 2]) <= mq (length X)) by (unfold mq; nia).
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c t1 (rev K1c ++ [l + 2]) (mq (S (length X'))) (length X') (or_intror eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + 1 + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [lia|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; lia|]. split; [lia|].
  intros l0 n r. specialize (R1 l0 n ([S0]^^1 *> mk6 *> [S0]^^c *> r)). cbn [app] in R1.
  rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc. eapply evstep_trans; [exact R1|].
  cbn [vdg vT vc] in EM.
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^c *> r) EM) as RC. cbn [lpow Str_app] in RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l0 (3 + (3 * j + n)) r).
Qed.
Theorem endword_t1_Dd_g0_law_nilc X : (0 <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 32 * Z.of_nat (length X) + 124 <= 128 * 4 ^ Z.of_nat (length X))%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [h] Z + Z.of_nat c = -32 * Eh [] X - 48 + 64 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 32 * length X + 76 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc tE *> r).
Proof.
  intros HE HS. pose proof (Inv_dg0 X HE) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_t1Dd0 K2 (length X) B1 ltac:(lia) ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev K2 ++ [0; 0; 0; 0; 2; 0]) <= md (length X)) by (unfold md; rewrite LK in I3; nia).
  destruct (finish2c tE (rev K2 ++ [0; 0; 0; 0; 2; 0]) (md (length X)) (2 + length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia)
              ltac:(lia))
    as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  rewrite Nat2Z.inj_add, Z.pow_add_r in A4 by lia. change (4 ^ Z.of_nat 2)%Z with 16%Z in A4.
  exists h, Z, (k + 1 + j), (4 + cf). split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3; cbn [length Nat.add]; rewrite !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) (oc_t1Dd0 D' K2 B6)) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
Theorem endword_t1_Dd_g2_law_nilc X : (8 <= Ew X)%Z ->
  (32 * Ew X + 4 * (Z.of_nat (md (length X)) + 1) + 32 * Z.of_nat (length X) + 124 <= 128 * 4 ^ Z.of_nat (length X))%Z ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh [h] Z + Z.of_nat c = -32 * (Eh [] X - 2) - 48 + 64 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (md (length X) + 1) + 32 * length X + 76 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regP [h] Z) (tc tE *> r).
Proof.
  intros HE HS. pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  pose proof (p4pos (length X)) as HP4.
  destruct (preP_core (dg X) (length X) t1 S1 S2) as (j & K2 & D' & B1 & B2 & B3 & B4 & B6 & R1).
  rewrite <- B2 in S3, S4. assert (LK : length K2 = 2 * length X) by (rewrite B3, dg_len; lia).
  assert (LX : 1 <= length X) by (destruct X; [cbn in HE; lia|cbn; lia]).
  destruct K2 as [|b K3]; [cbn [length] in LK; lia|]. cbn [length] in LK.
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_t1Dd2 b K3 (length X) B1 ltac:(lia) ltac:(lia) B4) as (I1 & I2 & I3).
  assert (Hm : potD 1 (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]) <= md (length X)) by (unfold md; nia).
  destruct (finish2c tE (rev (S b :: K3) ++ [1; 0; 0; 0; 2; 0]) (md (length X)) (2 + length X) (or_introl eq_refl) I1 Hm
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia)
              ltac:(lia))
    as (h & Z & k & cf & Hh & A1 & A2 & A3 & A4 & A5 & R).
  rewrite Nat2Z.inj_add, Z.pow_add_r in A4 by lia. change (4 ^ Z.of_nat 2)%Z with 16%Z in A4.
  exists h, Z, (k + 1 + j), (4 + cf). split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3; cbn [length Nat.add]; rewrite !p4S; h01 h; lia|]. split; [lia|].
  intros l n r. change (regP [] X) with (enc (2 :: dg X ++ [0])). eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) (oc_t1Dd2 D' b K3 B6)) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
