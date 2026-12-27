From L3 Require Import c0_to_c0_closure d28_to_d44_partial e12_to_e17_bval e48_to_e88_norm e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3e15_psi lin3e82_word lin3e86_obj.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3d28_dd lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e86_obj
 lin3e90_dig lin3e90_inv lin3e90_mark lin3e90_endw lin3e90_vfin.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma walk_pushT Dg Kc : walk (map (fun x => 2 + x) Dg ++ stkL Kc) [Tp] = Some (enc (2 :: rev Kc ++ rev Dg)).
Proof.
  replace (map (fun x => 2 + x) Dg ++ stkL Kc) with (stkL (Dg ++ Kc)) by (unfold stkL; rewrite map_app, app_assoc; reflexivity).
  rewrite walk_Tp, rev_app_distr. reflexivity.
Qed.
Ltac wpT Dg Kc := let H := fresh in pose proof (walk_pushT Dg Kc) as H; cbn [map Nat.add app] in H; cbn [app]; rewrite H; clear H.
Lemma Eh_k Hd X Z a : length Z = a + length X -> (Eh Hd Z - 4 ^ Z.of_nat a * Eh Hd X = Ew Z - 4 ^ Z.of_nat a * Ew X)%Z.
Proof. intro L. unfold Eh. rewrite L, !Nat2Z.inj_succ, Nat2Z.inj_add, !Z.pow_succ_r, Z.pow_add_r by lia. ring. Qed.
Lemma dn_t1Db0 K2 : AK (0 :: K2) -> (0 <= fst (st (0%nat :: K2)))%Z -> (1 <= snd (st (0%nat :: K2)))%Z ->
  Inv ((rev K2 ++ [0; 0; 2; 0; 0]) ++ [0; 0]) /\ fs ((rev K2 ++ [0; 0; 2; 0; 0]) ++ [0; 0]%nat) = (64 * fst (st (0%nat :: K2)) + 74)%Z /\
  potD 1 ((rev K2 ++ [0; 0; 2; 0; 0]) ++ [0; 0]) <= potD 1 (rev (0 :: K2)) + 2 * (length K2 + 3).
Proof.
  intros HA H1 H2. assert (HJ : J (0 :: K2) [0; 2; 0; 0; 0; 0]).
  { split; [exact HA|]. destruct (st (0 :: K2)) as [s t]. cbn [AD fst snd] in *. unfold step. change (hf 0) with 0%Z. change (hf 2) with 1%Z.
    cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2].
  replace ((rev K2 ++ [0; 0; 2; 0; 0]) ++ [0; 0]) with (rev (0 :: K2) ++ [0; 2; 0; 0; 0; 0]) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
  split; [exact I1|]. split.
  - unfold fs. rewrite I2. destruct (st (0 :: K2)) as [s t]. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite (pot_zip1 K2 0). cbn [length Nat.even potD potK negb Nat.sub]. rewrite ?Nat.mul_0_r. lia.
Qed.
Theorem endword_t1_Db_g0_law Hd X : hok Hd = true -> (Z.of_nat (length X) <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 3 + length X /\
    (Eh Hd Z + Z.of_nat c = 64 * Eh Hd X + 152)%Z /\ c <= 32 * length X + 68 /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> Db *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K2 & D' & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  destruct (dn_t1Db0 K2 B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finishV Hd (rev K2 ++ [0; 0; 2; 0; 0]) 0 (5 * length X + 6) (3 + length X) HH ltac:(lia) I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_k Hd X Z 3 A3) as HK; change (4 ^ Z.of_nat 3)%Z with 64%Z in HK; lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  assert (EM : ocontact (enc (2 :: Hd ++ D')) t1 0 ODb = Some (enc (2 :: Hd ++ rev K2 ++ [0; 0; 2; 0; 0]), t11, 4, 0, None)).
  { change (enc (2 :: Hd ++ D')) with (Tp :: T1 :: enc (Hd ++ D')). cbn [ocontact]. rewrite B6. cbn [oend o1 o1z d1z option_map pushK].
    wp [0] (0 :: K2 ++ rev Hd) 2 [T0; T0] [0; 0]. change (0 :: K2 ++ rev Hd) with ((0 :: K2) ++ rev Hd).
    rewrite rev_app_distr, rev_involutive. cbn [rev]. rewrite <- !app_assoc. reflexivity. }
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) EM) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
Lemma dn_t1Db2 b K3 : AK (0 :: b :: K3) -> (4 <= fst (st (0%nat :: b :: K3)))%Z -> (1 <= snd (st (0%nat :: b :: K3)))%Z ->
  Inv ((rev (S b :: K3) ++ [1; 0; 2; 0; 0]) ++ [0; 0]) /\
  fs ((rev (S b :: K3) ++ [1; 0; 2; 0; 0]) ++ [0; 0]%nat) = (64 * fst (st (0%nat :: b :: K3)) + 10)%Z /\
  potD 1 ((rev (S b :: K3) ++ [1; 0; 2; 0; 0]) ++ [0; 0]) <= potD 1 (rev (0 :: b :: K3)) + 1 + 2 * (length K3 + 4).
Proof.
  cbn [AK st]. intros (_ & HB & HA). destruct (st K3) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2.
  pose proof (hf_spec b). pose proof (hf_spec (S b)).
  assert (HJ : J (S b :: K3) [1; 0; 2; 0; 0; 0; 0]).
  { split; [cbn [AK]; rewrite ES; cbn [fst]; split; [lia|exact HA]|]. cbn [st]. rewrite ES. cbn [AD]. unfold step.
    change (hf 0) with 0%Z. change (hf 1) with 0%Z. change (hf 2) with 1%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2].
  replace ((rev (S b :: K3) ++ [1; 0; 2; 0; 0]) ++ [0; 0]) with (rev (S b :: K3) ++ [1; 0; 2; 0; 0; 0; 0]) by (rewrite <- !app_assoc; reflexivity).
  split; [exact I1|]. split.
  - unfold fs. rewrite I2. cbn [st]. rewrite ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite pot_zip1. cbn [length Nat.even potD potK negb Nat.sub]. rewrite ?Nat.mul_0_r. lia.
Qed.
Theorem endword_t1_Db_g2_law Hd X : hok Hd = true -> (Z.of_nat (length X) + 8 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 3 + length X /\
    (Eh Hd Z + Z.of_nat c = 64 * (Eh Hd X - 2) + 152)%Z /\ c <= 32 * length X + 72 /\
    forall l n r, cfgR l n (regP Hd X) (tc t1 *> [S0]^^2 *> Db *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH HE. destruct (preP_law Hd X t1 HH ltac:(lia)) as (j & K2 & D' & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [cbn in HE; lia|cbn; lia]).
  destruct K2 as [|b K3]; [cbn [length] in B4; lia|]. cbn [length] in B4.
  destruct (dn_t1Db2 b K3 B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finishV Hd (rev (S b :: K3) ++ [1; 0; 2; 0; 0]) 0 (5 * length X + 7) (3 + length X) HH ltac:(lia) I1 ltac:(lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; lia) ltac:(lia) ltac:(lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_k Hd X Z 3 A3) as HK; change (4 ^ Z.of_nat 3)%Z with 64%Z in HK; lia|]. split; [lia|].
  intros l n r. eapply evstep_trans; [apply R1|].
  assert (EM : ocontact (enc (2 :: Hd ++ D')) t1 2 ODb = Some (enc (2 :: Hd ++ rev (S b :: K3) ++ [1; 0; 2; 0; 0]), t11, 4, 0, None)).
  { change (enc (2 :: Hd ++ D')) with (Tp :: T1 :: enc (Hd ++ D')). cbn [ocontact]. rewrite B6.
    change (stkL (0 :: (b :: K3) ++ rev Hd)) with (2 :: S (S b) :: stkL (K3 ++ rev Hd)). cbn [oend o1 o1z d1z option_map pushK].
    change (3 :: S (S (S b)) :: stkL (K3 ++ rev Hd)) with (stkL (1 :: S b :: K3 ++ rev Hd)).
    wp [0] (1 :: S b :: K3 ++ rev Hd) 2 [T0; T0] [0; 0]. change (1 :: S b :: K3 ++ rev Hd) with ((1 :: S b :: K3) ++ rev Hd).
    rewrite rev_app_distr, rev_involutive. cbn [rev]. rewrite <- !app_assoc. reflexivity. }
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l (3 * j + n) ([S0]^^cf *> r) EM) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l (3 + (3 * j + n)) r).
Qed.
Lemma dn_VDd23 l K1c e : l <= 1 -> 4 <= e <= 5 -> AK (0 :: l :: K1c) -> (14 <= fst (st (0%nat :: l :: K1c)))%Z -> (1 <= snd (st (0%nat :: l :: K1c)))%Z ->
  Inv ((rev K1c ++ [l + e; 0; 0; 0]) ++ [2; 0]) /\
  fs ((rev K1c ++ [l + e; 0; 0; 0]) ++ [2; 0]%nat) = (16 * fst (st (0%nat :: l :: K1c)) - 32 * Z.of_nat e + 6)%Z /\
  potD 1 ((rev K1c ++ [l + e; 0; 0; 0]) ++ [2; 0]) <= potD 1 (rev (0 :: l :: K1c)) + e + 1.
Proof.
  intros Hl He. cbn [AK st]. intros (_ & _ & HA). destruct (st K1c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2.
  pose proof (hf_spec (l + e)).
  assert (HJ : J K1c [l + e; 0; 0; 0; 2; 0]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step. change (hf 0) with 0%Z. change (hf 2) with 1%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2].
  replace ((rev K1c ++ [l + e; 0; 0; 0]) ++ [2; 0]) with (rev K1c ++ [l + e; 0; 0; 0; 2; 0]) by (rewrite <- !app_assoc; reflexivity).
  split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - rewrite pot_zip by discriminate. rewrite pot_zip1. cbn [length Nat.even potD potK negb Nat.sub]. rewrite ?Nat.mul_0_r. lia.
Qed.
Lemma endword_V_Dd_g23 Hd X g : hok Hd = true -> X <> [] -> 2 <= g <= 3 -> (Z.of_nat (length X) + 4 * Z.of_nat g + 20 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh Hd Z + Z.of_nat c = 16 * Eh Hd X - 64 * Z.of_nat g - 112)%Z /\ c <= 16 * length X + 4 * g + 44 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^g *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH HX Hg HE.
  destruct (preVO_law Hd X HH HX ltac:(lia)) as (j & l & K1c & B' & lo' & Ks & Hl & B1 & B2 & B3 & B4 & B5 & HS & HO & R1).
  pose proof (Ew_ub X) as HU. rewrite p4S in HU.
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (dn_VDd23 l K1c (g + 2) Hl ltac:(lia) B1 ltac:(lia) ltac:(lia)) as (I1 & I2 & I3).
  destruct (finishV Hd (rev K1c ++ [l + (g + 2); 0; 0; 0]) 2 (length X + (g + 2) + 1) (2 + length X) HH ltac:(clear;lia) I1 ltac:(clear - B5 I3;lia)
              ltac:(rewrite length_app, length_rev; cbn [length]; (clear - B4;lia)) ltac:(clear - LX;lia) ltac:(clear - B2 HE Hg I2;lia)) as (Z & k & cf & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + 1 + j), (4 + cf). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [pose proof (Eh_k Hd X Z 2 A3) as HK; change (4 ^ Z.of_nat 2)%Z with 16%Z in HK; lia|]. split; [lia|].
  intros l0 n r.
  assert (EM : ocontact (enc (2 :: Hd ++ B')) (tailOf lo') g ODd = Some (enc (2 :: Hd ++ rev K1c ++ [l + (g + 2); 0; 0; 0]), t0011, 4, 0, None)).
  { change (enc (2 :: Hd ++ B')) with (Tp :: T1 :: enc (Hd ++ B')). cbn [ocontact]. rewrite HS, HO.
    destruct l as [|[|l]]; [| |lia]; destruct g as [|[|[|[|g]]]]; try lia; cbn [d11 d011 option_map pushK Nat.add].
    - wpT [0; 0; 0; 4] (K1c ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wpT [0; 0; 0; 5] (K1c ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wpT [0; 0; 0; 5] (K1c ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity.
    - wpT [0; 0; 0; 6] (K1c ++ rev Hd). rewrite rev_app_distr, rev_involutive, <- !app_assoc. reflexivity. }
  eapply evstep_trans; [apply R1|].
  pose proof (ocontact_sound _ _ _ _ _ _ _ _ _ l0 (3 * j + n) ([S0]^^cf *> r) EM) as RC. cbn [after] in RC.
  rewrite zsplit. eapply evstep_trans; [apply progress_evstep; exact RC|].
  replace (3 * (k + 1 + j) + n) with (3 * k + (3 + (3 * j + n))) by lia. apply (R l0 (3 + (3 * j + n)) r).
Qed.
Theorem endword_V_Dd_g2_law Hd X : hok Hd = true -> X <> [] -> (Z.of_nat (length X) + 28 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh Hd Z + Z.of_nat c = 16 * (Eh Hd X - 2) - 208)%Z /\ c <= 16 * length X + 52 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^2 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH HX HE. destruct (endword_V_Dd_g23 Hd X 2 HH HX ltac:(lia) ltac:(lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
Theorem endword_V_Dd_g3_law Hd X : hok Hd = true -> X <> [] -> (Z.of_nat (length X) + 32 <= Ew X)%Z ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 2 + length X /\
    (Eh Hd Z + Z.of_nat c = 16 * (Eh Hd X - 3) - 256)%Z /\ c <= 16 * length X + 56 /\
    forall l n r, cfgR l n (regV Hd X) (tc (vtail X) *> [S0]^^3 *> Dd *> [S0]^^c *> r) -[tm]->* cfgR l (3 * k + n) (regV Hd Z) (tc (vtail Z) *> r).
Proof.
  intros HH HX HE. destruct (endword_V_Dd_g23 Hd X 3 HH HX ltac:(clear;lia) ltac:(clear - HE;lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, k, c. repeat split; try assumption; lia.
Qed.
