(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c2_to_c9_glue d18_to_d26_hand e15_to_e17_bval e17_to_e54_endl e54_to_e90_res r2_to_r6_sym r_to_t_count.
From L3 Require lin3e51_vbf lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e51_vb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d25_train lin3s3_fdesc lin3d26_debris lin3c2_coll
 lin3e50_btrain lin3e51_blife lin3e51_wake.
Lemma c_wake1 : forall l r, l {{B}}> [1;0;1;1;1] *> r -[tm]->* l <* <[0;1;1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Lemma wake1_r l K Y r : CBr l (2%nat :: K) [] ([S1] *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l K) 2%nat) [3%nat] Y r.
Proof. unfold CBr, base. cbn [rs rc ls lpow Str_app app]. exact (c_wake1 (ls l K <* [S1;S1] <* [S0]) (rs Y r)). Qed.
Local Open Scope nat_scope.
Definition dstk2 (p : nat) : list nat := dstk (p - 1) ++ [2; 6 * Lp p - 1].
Lemma wake_lower p T Y l K N g r : T = tE \/ T = t1 -> 2 <= p ->
  Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 2)) -> N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 9 ->
  CBr l (2 :: K) [] ([S1] *> rs (T1 :: Y) (tc T *> [S0]^^(N + g) *> r)) -[tm]->*
  cfgR (ls (ls l K) [2; 6 * Lp p - 1]) 2 (enc (phiO (p-1) (2 * Lp (p-1) - 2)))
       (tc T *> [S0]^^(Bgap (p-1) + g) *> r).
Proof.
  intros HT Hp EY HN. pose proof (Lp_ge5 p ltac:(lia)) as HL.
  destruct (conjO p (2 * Lp p - 2) T HT ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 2 - 1) with (2 * Lp p - 3) in Hc by lia. rewrite <- EY in Hc.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C. fold (clO p (2 * Lp p - 3)) in C.
  assert (HC : c <= N) by (pose proof (clO_le p (2 * Lp p - 3)); pose proof (Lp_ge p); lia).
  eapply evstep_trans; [apply wake1_r|]. replace (N+g) with (c+(N-c+g)) by lia. rewrite zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls l K) 2) Y T _ T c ([S0]^^(N-c+g) *> r) Hc)|].
  replace (6 * Lp p - 1) with (6 + 3 * (2 * Lp p - 3) + 2) by lia.
  apply drop_O; [exact HT|exact Hp|lia|].
  pose proof (Bgap_eq (p-1)). assert (Lp p = 4 * Lp (p-1) + 1) by (replace p with (S (p-1)) at 1 by lia; reflexivity).
  lia.
Qed.
Theorem Blife2 p Y : 2 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 2)) ->
  forall l K N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 9 ->
  CBr l (2 :: K) [] ([S1] *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  CHr l (dstk2 p ++ K) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY l K N g r HN.
  eapply evstep_trans; [exact (wake_lower p tE Y l K N g r (or_introl eq_refl) Hp EY HN)|].
  eapply evstep_trans; [exact (Bdesc (p-1) ltac:(lia) _ _ g r (Bgap_eq _))|].
  unfold CHr, dstk2. rewrite !ls_app'. apply evstep_refl.
Qed.
Section WKV.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 2 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 2)).
Variables (N g : nat).
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 9.
Lemma life_walk2 D l m r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(6 * Lp p - 3) *> trainR (dts p) (Db *> [S0]^^g *> r)).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  eapply evstep_trans; [exact (Blife2 p Y Hp EY (base l m) (stk D) N g r HN)|].
  unfold CHr at 1. rewrite ls_app'.
  exact (result_digits _ _ _ _ (base l m) D
    (short_pair _ _ _ _ p ltac:(lia) (result_B (p-1) ([S0]^^g *> r))) HD).
Qed.
End WKV.
End lin3e51_vb.

Module lin3e107_frzv.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_word lin3e51_vb lin3e90_dig
 lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz.
Local Open Scope nat_scope.
Lemma dn_vA l K1c P : l <= 1 -> AK (0 :: l :: K1c) -> (6 <= fst (st (0%nat :: l :: K1c)))%Z -> (0 <= snd (st (0%nat :: l :: K1c)))%Z ->
  potD 1 (rev (0 :: l :: K1c)) <= P ->
  Inv ((rev K1c ++ [l + 2]) ++ [0; 0]) /\
  fin ((rev K1c ++ [l + 2]) ++ [0; 0]) = (2 * snd (st (0%nat :: l :: K1c)) + 8, 2 * fst (st (0%nat :: l :: K1c)) - 7)%Z /\
  potD 1 ((rev K1c ++ [l + 2]) ++ [0; 0]) <= 2 * length K1c * P + 4 * (length K1c + 1).
Proof. intros Hl HA H1 H2 HP. pose proof (hf_spec (l + 2)). rewrite <- app_assoc. cbn [app]. dig K1c [l + 2; 0; 0] P HP. Qed.
Lemma dn_vB K2c P : AK (0 :: 0 :: K2c) -> (6 <= fst (st (0%nat :: 0%nat :: K2c)))%Z -> potD 1 (rev (0 :: 0 :: K2c)) <= P ->
  Inv (rev K2c ++ [2]) /\
  (2 * fst (fin (rev K2c ++ [2%nat])) = snd (st (0%nat :: 0%nat :: K2c)) + 3 /\
   2 * snd (fin (rev K2c ++ [2%nat])) = fst (st (0%nat :: 0%nat :: K2c)) - 4)%Z /\
  potD 1 (rev K2c ++ [2]) <= 2 * length K2c * P + 4 * (length K2c + 1).
Proof. intros HA H1 HP. dig K2c [2] P HP. Qed.
Lemma pot_rev_exs K : potD 1 (rev K) <= 2 * length K * (exs K + 1).
Proof.
  destruct K as [|f K']; [cbn; lia|]. rewrite pot_zip1. cbn [exs length].
  pose proof (potK_exs K' false) as Q1.
  nia.
Qed.
Lemma dn_vC K3 P : AK (0 :: K3) -> potD 1 (rev (0 :: K3)) <= P ->
  Inv (rev K3) /\ (2 * fs (rev K3) = snd (st (0%nat :: K3)) - 1)%Z /\ potD 1 (rev K3) <= 2 * length K3 * (P + 1).
Proof.
  cbn [AK st]. intros (_ & HA) HP. destruct (st K3) as [s t] eqn:ES. unfold step. cbn [fst snd].
  destruct (J_unzip K3 [] (conj HA I)) as [I1 I2]. rewrite app_nil_r in I1, I2. split; [exact I1|]. split.
  - unfold fs. rewrite I2, ES. cbn [stD fst]. lia.
  - rewrite pot_zip1 in HP. cbn [potK] in HP. pose proof (exs_potK K3 false) as Q. pose proof (pot_rev_exs K3) as Q2.
    assert (Q3 : 2 * length K3 * (exs K3 + 1) <= 2 * length K3 * (P + 1)) by (apply Nat.mul_le_mono_l; lia).
    lia.
Qed.
Definition mvn (n0 q : nat) : nat := 2 * (n0 + 1) * (2 * (n0 + 1) * (2 * n0 * q + 4 * (n0 + 1)) + 4 * (n0 + 2) + 1).
Definition fzV (Y : list rt) (r : side) : side := [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r.
(* a V register, one blank and a frozen word that wakes: any first blank N - 3, any far part Far and wake result Beh (WT: the wake); the laws for the single words are instances *)
Section CellV.
Variables (N : nat) (Y : list rt).
Variables Far Beh : side -> side.
Hypothesis WT : forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(N - 3) *> Beh r).
Lemma frzV_coreN B0 lo P0 : lo <= 2 -> Inv (B0 ++ [lo; 0]) -> potD 1 (B0 ++ [lo; 0]) <= P0 ->
  (6 <= fst (fin (B0 ++ [lo; 0%nat])))%Z -> (0 <= snd (fin (B0 ++ [lo; 0%nat])))%Z ->
  exists j K3, Inv (rev K3) /\ (2 * fs (rev K3) = snd (fin (B0 ++ [lo; 0%nat])) + 1)%Z /\ length K3 = length B0 + 1 /\
    potD 1 (rev K3) <= mvn (length B0) P0 /\
    forall l n r, cfgR l n (enc (2 :: B0)) (tc (tailOf lo) *> [S0]^^1 *> fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(N - 3) *> Beh r).
Proof.
  intros Hlo HS1 HS2 HS3 HS4.
  destruct (preV_core [] B0 lo 1 P0 ltac:(constructor) Hlo ltac:(lia) HS1 HS2)
    as (j & l & K1c & B' & lo' & [Hl _] & B1 & B2 & B3 & B4 & EM & R1).
  rewrite <- B2 in HS3, HS4.
  destruct (dn_vA l K1c P0 Hl B1 HS3 HS4 B4) as (I1 & I2 & I3).
  set (m1 := 2 * length K1c * P0 + 4 * (length K1c + 1)) in *.
  destruct (preV_core [] (rev K1c ++ [l + 2]) 0 1 m1 ltac:(constructor) ltac:(lia) ltac:(lia) I1 I3) as (j2 & l2 & K2c & B2' & lo2' & Hl2 & C1 & C2 & C3 & C4 & EM2 & R2).
  assert (l2 = 0) by lia. subst l2. cbn [app vdg vT vc Nat.add] in EM2, R2.
  assert (LK2 : length K2c = length K1c + 1) by (rewrite C3, length_app, length_rev; cbn [length]; lia).
  assert (C5 : (6 <= fst (st (0%nat :: 0%nat :: K2c)))%Z) by (rewrite C2, I2; cbn [fst]; clear - HS4; lia).
  destruct (dn_vB K2c m1 C1 C5 C4) as (J1 & [J2 J2'] & J3).
  set (m2 := 2 * length K2c * m1 + 4 * (length K2c + 1)) in *.
  destruct (preP_core [] (rev K2c) 2 m2 t1 ltac:(constructor) eq_refl J1 J3) as (j3 & K3 & D3 & _ & E1 & E2 & E3 & E4 & E5 & R3).
  cbn [app rev] in E5, R3. rewrite app_nil_r in E5.
  destruct (dn_vC K3 m2 E1 E4) as (F1 & F2 & F3).
  exists (j3 + 1 + (1 + j2) + (1 + j)), K3.
  split; [exact F1|].
  split; [rewrite F2, E2, <- B2; rewrite C2, I2 in J2'; cbn [snd fst] in J2'; lia|].
  split; [rewrite E3, length_rev; lia|].
  split.
  { assert (LK3 : length K3 = length K2c) by (rewrite E3, length_rev; reflexivity).
    unfold mvn. subst m2 m1. rewrite LK3, LK2, B3 in F3. replace (length B0 + 2) with (length B0 + 1 + 1) by lia. exact F3. }
  intros l0 n r. cbn [app] in R1, EM.
  eapply evstep_trans; [apply R1|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S1] *> rs (T1 :: T0 :: T1 :: Y) (Far r)) EM) as RC.
  cbn [vdg vT vc] in RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  change (tc t1 *> [S1] *> rs (T1 :: T0 :: T1 :: Y) (Far r))
    with (tc t11 *> [S0]^^1 *> mk6 *> [S0]^^0 *> rs (T1 :: Y) (Far r)).
  eapply evstep_trans; [apply R2|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j2 + (3 + (3 * j + n))) (rs (T1 :: Y) (Far r)) EM2) as RC2.
  eapply evstep_trans; [apply progress_evstep; exact RC2|].
  eapply evstep_trans; [apply R3|].
  eapply evstep_trans; [apply progress_evstep; exact (WT D3 K3 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j2) + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j2 + (3 + (3 * j + n)))))) by (clear;lia).
  apply evstep_refl.
Qed.
Theorem frozen_V_law_hdN h X : h <= 1 -> X <> [] -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mvn (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mvn (2 * length X) (length X) + 1) + 12 * length X + 3 <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - 1) - 1 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mvn (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^1 *> fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - 3 - c) *> Beh r).
Proof.
  intros Hh HX HE HS HR. destruct (regV_form X HX) as (B & lo & ED & Hlo & LB0 & EV & ET).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  rewrite ED, app_assoc in S1, S2, S3, S4.
  assert (LB : length ([h] ++ B) = 2 * length X).
  { cbn [app length]. lia. }
  destruct (frzV_coreN ([h] ++ B) lo (length X) Hlo S1 S2
              ltac:(h01 h; lia) ltac:(h01 h; lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] (rev K3) (mvn (2 * length X) (length X)) (length X) (or_introl eq_refl) eq_refl F1 F4
              ltac:(rewrite length_rev; (clear - F3;lia)) LX ltac:(h01 h; (clear - F2 HS S4;lia))) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; (clear - A4 F2 S3 S4;lia)|]. split; [lia|].
  intros l0 n r. rewrite EV, ET.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N - 3) with (c + (N - 3 - c)) at 1 by (clear - A3 A5 HR LX;lia). rewrite zeros_add.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by (clear;lia). apply (R l0 (3 * j + n) _).
Qed.
Theorem frozen_V_law_nilN X : 2 <= length X -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mvn (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mvn (2 * length X - 1) (length X) + 1) + 32 * length X + 3 <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - 1) - 1 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mvn (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^1 *> fzV Y (Far r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(N - 3 - c) *> Beh r).
Proof.
  intros LX HE HS HR. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (regV_form X HX) as (B & lo & ED & Hlo & LB0 & EV & ET).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  rewrite ED in S1, S2, S3, S4.
  assert (LB : length B = 2 * length X - 1).
  { cbn [app length]. lia. }
  destruct (frzV_coreN B lo (length X) Hlo S1 S2 ltac:(lia) ltac:(lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c tE (rev K3) (mvn (2 * S (length X') - 1) (S (length X'))) (length X') (or_introl eq_refl) F1 F4
              ltac:(rewrite length_rev; lia) ltac:(lia) ltac:(lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [(clear - A3 LX;lia)|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; h01 h; (clear - A4 F2 S3 S4;lia)|]. split; [lia|].
  intros l0 n r. rewrite EV, ET.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N - 3) with (c + (N - 3 - c)) at 1 by (clear - A5 HR LX;lia). rewrite zeros_add.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End CellV.
Section FrzV.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Lemma wake_touch D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind p' g r).
Proof. intro HS. apply (touch_walk _ _ _ _ _ _ HS). rewrite stkL_stk. exact (life_walk2 p' Y Hp EY N g HN (1 :: rev K3) l (3 + n) r ltac:(discriminate)). Qed.
End FrzV.
End lin3e107_frzv.

Module lin3e107_sweep.
Import lin3b1_jump lin3e17_val lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e93_sweep lin3e107_frzv.
Local Open Scope nat_scope.
Definition mvnZ (n0 q : Z) : Z := (2 * (n0 + 1) * (2 * (n0 + 1) * (2 * n0 * q + 4 * (n0 + 1)) + 4 * (n0 + 2) + 1))%Z.
Lemma mvn_Z n0 q : mvnZ (Z.of_nat n0) (Z.of_nat q) = Z.of_nat (mvn n0 q). Proof. unfold mvnZ, mvn. lia. Qed.
Definition kOf (s : sst) : kd := let '(k, _, _, _) := s in k.
End lin3e107_sweep.
