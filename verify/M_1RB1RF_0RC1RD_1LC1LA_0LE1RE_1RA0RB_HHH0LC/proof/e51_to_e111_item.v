(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb e12_to_e17_bval e48_to_e88_norm
 e51_to_e93_frz e54_to_zg_touch e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res.
From L3 Require lin3e93_sweep.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e98_frz0.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word
 lin3e88_dec lin3e51_blife lin3e51_wake lin3e51_wakef lin3e54_wake0 lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3zg_touch.
Local Open Scope nat_scope.
Definition fbehind0 (p g : nat) (r : side) : side := trainR (dts p) (Db *> [S0]^^g *> r).
Definition Nfz (p : nat) : nat := 8 * Lp p + 4 * p + 12 - rl (Tp :: T1 :: fzr p).
Lemma frz_room0 p : Nfz p + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Proof.
  unfold Nfz. pose proof (clO_le p (2 * Lp p - 1)) as HC. unfold clO in HC. rewrite <- fzr_eq in HC.
  pose proof (lin3d18_late.Lp_ge p) as HL. lia.
Qed.
Section Frz0.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Definition mf0 (q : nat) : nat := 2 * (2 * q + 1) * q.
Theorem frozen_tE_g0_law_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf0 (length X)) + 1) + 12 * Z.of_nat (length X) + 16 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf0 (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * Eh [h] X - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf0 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> fzB p ([S0]^^(N + g) *> r)) -[tm]->+
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehind0 p g r).
Proof. exact (touch0_hd _ _ _ (touch_wakes 0 _ _ _ _ ltac:(lia) (frozen_wakes p N g Hp HN)) h X). Qed.
End Frz0.
End lin3e98_frz0.

Module lin3e51_vb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3c3_marker lin3d25_train lin3s3_fdesc lin3d26_debris lin3c2_coll
 lin3e50_btrain lin3e51_blife lin3e51_wake.
Lemma c_wake1 : forall l r, l {{B}}> [1;0;1;1;1] *> r -[tm]->* l <* <[0;1;1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Lemma wake1_r l K Y r : CBr l (2%nat :: K) [] ([S1] *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l K) 2%nat) [3%nat] Y r.
Proof. unfold CBr, base. cbn [rs rc ls lpow Str_app app]. exact (c_wake1 (ls l K <* [S1;S1] <* [S0]) (rs Y r)). Qed.
Local Open Scope nat_scope.
Lemma level_cost_s q s c : 2 <= q -> s <= 2 * Lp q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) tE = Some (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)), tE, c) ->
  usedF (FO q tE) s s + usedEnd (FO q tE) + c + clO q s = 3 * s + 12 + clO (q - 1) (2 * Lp (q - 1) - 2).
Proof.
  intros Hq Hs HR.
  assert (HF : famOK (FO q tE)) by (left; reflexivity).
  pose proof (usedF_eq (FO q tE) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd tlen tc length] in U.
  pose proof (roundT_cells _ _ _ _ _ (shedO q tE)) as C2. cbn [tlen tc length] in C2.
  assert (UE : usedEnd (FO q tE) = 0).
  { unfold usedEnd, cdiff. cbn [phiF endF fst snd tlen tc length]. lia. }
  pose proof (roundT_cells _ _ _ _ _ HR) as C1. cbn [tlen tc length] in C1.
  destruct (shed_out_split (q - 1)) as (Y & HY1 & HY2). replace (S (q - 1)) with q in HY1 by lia.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold clO. rewrite UE. lia.
Qed.
Definition dstk2 (p : nat) : list nat := dstk (p - 1) ++ [2; 6 * Lp p - 1].
Theorem Blife2 p Y : 2 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 2)) ->
  forall l K N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 9 ->
  CBr l (2 :: K) [] ([S1] *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  CHr l (dstk2 p ++ K) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY l K N g r HN. pose proof (Lp_ge5 p ltac:(lia)) as HL. pose proof (Lp_ge5 (p - 1) ltac:(lia)) as HL1.
  assert (ELp : Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
  destruct (conjO p (2 * Lp p - 2) tE (or_introl eq_refl) ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp p - 2 - 1) with (2 * Lp p - 3) in Hc0 by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C0. cbn [tlen tc length] in C0. rewrite <- EY in C0, Hc0.
  destruct (conjO (p - 1) (2 * Lp (p - 1) - 1) tE (or_introl eq_refl) ltac:(lia)) as [c1 Hc1].
  replace (2 * Lp (p - 1) - 1 - 1) with (2 * Lp (p - 1) - 2) in Hc1 by lia.
  pose proof (level_cost_s p (2 * Lp p - 3) c1 Hp ltac:(lia) Hc1) as LC.
  pose proof (clO_le (p - 1) (2 * Lp (p - 1) - 2)) as BD. pose proof (Lp_ge (p - 1)) as HG.
  set (b := usedF (FO p tE) (2 * Lp p - 3) (2 * Lp p - 3) + usedEnd (FO p tE) + c1) in *.
  set (D' := 8 * Lp (p - 1) + 4 * (p - 1) + 9 - clO (p - 1) (2 * Lp (p - 1) - 2)).
  unfold clO in LC, BD.
  assert (EN : N = c0 + (b + D')) by (unfold D', clO; lia).
  eapply evstep_trans; [apply wake1_r|].
  rewrite EN, <- !Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls l K) 2) Y tE _ tE c0 ([S0]^^(b + (D' + g)) *> r) Hc0)|].
  destruct (fstep p tE (2 * Lp p - 3) 2 (b + (D' + g)) (ls l K) r _ _ c1 (or_introl eq_refl) Hp ltac:(lia) Hc1 ltac:(fold b; lia))
    as (_ & _ & R1).
  fold b in R1.
  eapply evstep_trans; [exact R1|].
  replace (b + (D' + g) - b) with (D' + g) by lia.
  eapply evstep_trans; [exact (Bdesc (p - 1) ltac:(lia) (ls (ls l K) [2; 6 + 3 * (2 * Lp p - 3) + 2]) D' g r ltac:(unfold D'; lia))|].
  unfold CHr, dstk2. rewrite !ls_app'.
  replace (6 + 3 * (2 * Lp p - 3) + 2) with (6 * Lp p - 1) by lia. apply evstep_refl.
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
  pose proof (Lp_ge5 p ltac:(lia)) as HL.
  assert (ELp : Lp p = 4 * Lp (p - 1) + 1) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
  assert (HW : walk (dstk2 p ++ stk D) [T1] = Some (enc (inc_head D) ++ repeat Tp (6 * Lp p - 4) ++ T1 :: T0 :: wtl (p - 1))).
  { unfold dstk2. rewrite <- app_assoc, walk_app, walk_dstk.
    replace (6 * Lp p - 1) with (S (S (S (6 * Lp p - 4)))) by lia.
    cbn [app walk nz andb Nat.leb]. unfold wstep. cbn [Nat.sub repeat app tl0 nz andb Nat.leb walk].
    rewrite walk_stk by (try exact HD; reflexivity). cbn [tl0 repeat app]. reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ [] (or_introl eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_repP. cbn [rs rc]. rewrite rs_wtl.
  assert (ET : forall X : side, [S0]^^(6 * Lp p - 4) *> [S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp (p - 1)) *> trainR (dts (p - 1)) X =
                               [S0]^^(6 * Lp p - 3) *> trainR (dts p) X).
  { intro X. destruct p as [|p']; [lia|]. replace (S p' - 1) with p' in * by lia. cbn [dts trainR].
    change ([S0; S1; S1; S1] *> [S1; S1; S1] *> [S0]^^(6 * Lp p') *> trainR (dts p') X)
      with (S0 >> mk6 *> [S0]^^(6 * Lp p') *> trainR (dts p') X).
    rewrite zeros_S. replace (S (6 * Lp (S p') - 4)) with (6 * Lp (S p') - 3) by lia. reflexivity. }
  rewrite ET. apply evstep_refl.
Qed.
End WKV.
End lin3e51_vb.

Module lin3e107_frzv.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word
 lin3e88_dec lin3e51_vb lin3e90_dig lin3e90_inv lin3e90_run lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz List Arith
 NArith ZArith Bool ListNotations.
Local Open Scope nat_scope.
Lemma tch_last00 D0 : forall D D' j, tch D0 D D' j -> forall B, D = B ++ [0; 0] -> exists B', D' = B' ++ [0; 0].
Proof.
  intros D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros B EB; [eauto|]. subst D.
  rewrite dsc_app in E. destruct (dsc (rev D0) B) as [Dt|K2|]; try discriminate. injection E as E.
  destruct (app_split_tail D0 Dt D1 [0; 0] (eq_sym E) ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & _).
  exact (IH B1 E1).
Qed.
Lemma dsc_end00 K B Kf : dsc K (B ++ [0; 0]) = DEnd Kf -> exists K', Kf = 0 :: 0 :: K'.
Proof. rewrite dsc_app. destruct (dsc K B); try discriminate. cbn. intro H; injection H as <-. eauto. Qed.
Lemma dsc_end2 K B Kf : dsc K (B ++ [2]) = DEnd Kf -> exists K', Kf = 0 :: K'.
Proof.
  rewrite dsc_app. destruct (dsc K B) as [Dt|Kb|]; try discriminate. cbn [dsc Nat.leb].
  destruct Kb as [|[|p] K']; try discriminate. destruct K' as [|pp K'']; try discriminate.
  cbn. intro H; injection H as <-. eauto.
Qed.
Lemma tch_last2 D0 : forall D D' j, tch D0 D D' j -> forall B x, D = B ++ [x] -> x = 0 \/ x = 2 -> exists B' x', D' = B' ++ [x'] /\ (x' = 0 \/ x' = 2).
Proof.
  intros D D' j H. induction H as [D|D D1 D2 j E L H IH]; intros B x EB Hx; [eauto|]. subst D.
  rewrite dsc_app in E. destruct (dsc (rev D0) B) as [Dt|K2|]; try discriminate.
  - injection E as E.
    destruct (app_split_tail D0 Dt D1 [x] (eq_sym E) ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & _).
    exact (IH B1 x E1 Hx).
  - destruct Hx as [-> | ->]; [discriminate E|]. cbn [dsc Nat.leb] in E.
    destruct K2 as [|[|p] K']; try discriminate E.
    + destruct K' as [|pp K'']; discriminate E.
    + cbn [Nat.leb Nat.sub] in E. injection E as E. rewrite Nat.sub_0_r in E.
      assert (E' : D0 ++ D1 = (rev K' ++ [p]) ++ [0]) by (rewrite <- app_assoc; symmetry; exact E).
      destruct (app_split_tail D0 _ D1 [0] E' ltac:(rewrite L, length_app; cbn [length]; lia)) as (B1 & E1 & _).
      exact (IH B1 0 E1 (or_introl eq_refl)).
Qed.
Lemma preV00 B m : Inv (B ++ [0; 0]) -> potD 1 (B ++ [0; 0]) <= m ->
  exists j K1c B' lo', AK (0 :: 0 :: K1c) /\ st (0 :: 0 :: K1c) = fin (B ++ [0; 0]) /\ length K1c = length B /\
    potD 1 (rev (0 :: 0 :: K1c)) <= m /\
    mcontact (enc (2 :: B')) (tailOf lo') 1 = Some (enc (2 :: rev K1c ++ [2]), t1, 0) /\
    forall l0 n r, cfgR l0 n (enc (2 :: B)) (tc t11 *> r) -[tm]->* cfgR l0 (3 * j + n) (enc (2 :: B')) (tc (tailOf lo') *> r).
Proof.
  intros HI Hm.
  assert (Hne : B ++ [0; 0] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT [] m (B ++ [0; 0]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_V [] ltac:(constructor) _ _ _ P0 _ _ eq_refl ltac:(lia)) as (B' & lo' & EB & Hl' & R).
  destruct (tch_last00 [] _ _ _ P0 B eq_refl) as (B2 & EB2).
  cbn [rev] in P5. rewrite app_nil_r in P5.
  assert (E' : dsc [] (B' ++ [lo'; 0]) = DEnd K1) by (rewrite <- EB; exact P5).
  assert (LD : length D' = length B + 2) by (rewrite P3, length_app; cbn [length]; lia).
  destruct (vend _ _ _ 1 Hl' E') as (l & Kc & Ks & EK & Hl & HS & HM).
  assert (E2 : exists K', K1 = 0 :: 0 :: K') by (rewrite EB2 in P5; exact (dsc_end00 _ _ _ P5)).
  destruct E2 as (K' & EK2). rewrite EK2 in EK. injection EK as <- <-.
  subst K1.
  exists j, K', B', lo'. split; [exact P6|]. split; [congruence|].
  split; [cbn [length] in P8; lia|]. split; [lia|]. split; [|exact R].
  change (enc (2 :: B')) with (Tp :: T1 :: enc B'). cbn [mcontact]. rewrite HS, HM, (v2W_walk 0 1 K' ltac:(lia) ltac:(lia)).
  reflexivity.
Qed.
Lemma preP2 B m T : Inv (B ++ [2]) -> potD 1 (B ++ [2]) <= m ->
  exists j K3 D', AK (0 :: K3) /\ st (0 :: K3) = fin (B ++ [2]) /\ length K3 = length B /\ potD 1 (rev (0 :: K3)) <= m /\
    sweepE [3] (enc D') = End (stkL (0 :: K3)) /\
    forall l n r, cfgR l n (enc (2 :: B ++ [2])) (tc T *> r) -[tm]->* cfgR l (3 * j + n) (enc (2 :: D')) (tc T *> r).
Proof.
  intros HI Hm. assert (Hne : B ++ [2] <> []) by (intro E; apply app_eq_nil in E; destruct E; discriminate).
  destruct (preT [] m (B ++ [2]) Hm HI Hne) as (j & D' & K1 & Hj & P0 & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  destruct (tch_last2 [] _ _ _ P0 B 2 eq_refl (or_intror eq_refl)) as (B' & x' & EB & Hx). cbn [rev] in P5. rewrite app_nil_r in P5.
  assert (LD : length D' = length B + 1) by (rewrite P3, length_app; cbn [length]; lia).
  destruct K1 as [|k K2]; [cbn [length] in P8; lia|].
  assert (k = 0).
  { rewrite EB in P5. destruct Hx as [-> | ->]; [destruct (dsc_end0 _ _ _ P5) as (K' & EK)|destruct (dsc_end2 _ _ _ P5) as (K' & EK)]; congruence. }
  subst k. exists j, K2, D'. split; [exact P6|]. split; [congruence|]. split; [cbn [length] in P8; lia|]. split; [lia|].
  split; [exact (sweep_end _ _ P5)|]. intros l n r. exact (tch_P [] T ltac:(constructor) _ _ _ P0 l n r).
Qed.
Lemma dn_vA l K1c P : l <= 1 -> AK (0 :: l :: K1c) -> (6 <= fst (st (0%nat :: l :: K1c)))%Z -> (0 <= snd (st (0%nat :: l :: K1c)))%Z ->
  potD 1 (rev (0 :: l :: K1c)) <= P ->
  Inv ((rev K1c ++ [l + 2]) ++ [0; 0]) /\
  fin ((rev K1c ++ [l + 2]) ++ [0; 0]) = (2 * snd (st (0%nat :: l :: K1c)) + 8, 2 * fst (st (0%nat :: l :: K1c)) - 7)%Z /\
  potD 1 ((rev K1c ++ [l + 2]) ++ [0; 0]) <= 2 * length K1c * P + 4 * (length K1c + 1).
Proof.
  intros Hl. cbn [AK st]. intros (_ & _ & HA). destruct (st K1c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 H2 HP.
  pose proof (hf_spec (l + 2)).
  assert (HJ : J K1c [l + 2; 0; 0]).
  { split; [exact HA|]. rewrite ES. cbn [AD]. unfold step. change (hf 0) with 0%Z. cbn [fst snd]. repeat split; lia. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. rewrite <- app_assoc. cbn [app]. split; [exact I1|]. split.
  - rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. f_equal; lia.
  - replace (rev K1c ++ [l + 2; 0; 0]) with (rev (0 :: 0 :: (l + 2) :: K1c)) by (cbn [rev]; rewrite <- !app_assoc; reflexivity).
    rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length Nat.sub] in *.
    pose proof (potK_exs K1c false) as Q1. pose proof (exs_potK K1c true) as Q2.
    assert (Q3 : 2 * length K1c * exs K1c <= 2 * length K1c * P) by (apply Nat.mul_le_mono_l; lia).
    nia.
Qed.
Lemma dn_vB K2c P : AK (0 :: 0 :: K2c) -> (6 <= fst (st (0%nat :: 0%nat :: K2c)))%Z -> potD 1 (rev (0 :: 0 :: K2c)) <= P ->
  Inv (rev K2c ++ [2]) /\
  (2 * fst (fin (rev K2c ++ [2%nat])) = snd (st (0%nat :: 0%nat :: K2c)) + 3 /\
   2 * snd (fin (rev K2c ++ [2%nat])) = fst (st (0%nat :: 0%nat :: K2c)) - 4)%Z /\
  potD 1 (rev K2c ++ [2]) <= 2 * length K2c * P + 4 * (length K2c + 1).
Proof.
  cbn [AK st]. intros (_ & _ & HA). destruct (st K2c) as [s t] eqn:ES. unfold step in *. cbn [fst snd] in *. intros H1 HP.
  assert (HJ : J K2c [2]).
  { split; [exact HA|]. rewrite ES. cbn [AD fst]. change (hf 2) with 1%Z. split; [lia|exact I]. }
  destruct (J_unzip _ _ HJ) as [I1 I2]. split; [exact I1|]. split.
  - rewrite I2, ES. cbn [stD]. unfold step. cbn [fst snd]. lia.
  - change (rev K2c ++ [2]) with (rev (2 :: K2c)). rewrite pot_zip1. rewrite pot_zip1 in HP. cbn [potK negb length] in HP.
    pose proof (potK_exs K2c false) as Q1. pose proof (exs_potK K2c true) as Q2.
    assert (Q3 : 2 * length K2c * exs K2c <= 2 * length K2c * P) by (apply Nat.mul_le_mono_l; lia).
    nia.
Qed.
Lemma pot_rev_exs K : potD 1 (rev K) <= 2 * length K * (exs K + 1).
Proof.
  destruct K as [|f K']; [cbn; lia|]. rewrite pot_zip1. cbn [exs length].
  pose proof (potK_exs K' false) as Q1.
  assert (Q2 : 2 * length K' * exs K' <= 2 * S (length K') * (f - 1 + exs K' + 1)) by (apply Nat.mul_le_mono; lia).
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
Section FrzV.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Definition fzV (r : side) : side := [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r.
Lemma wake_touch D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind p' g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (life_walk2 p' Y Hp EY N g HN (1 :: rev K3) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
Lemma frzV_core B0 lo P0 : lo <= 2 -> Inv (B0 ++ [lo; 0]) -> potD 1 (B0 ++ [lo; 0]) <= P0 ->
  (6 <= fst (fin (B0 ++ [lo; 0%nat])))%Z -> (0 <= snd (fin (B0 ++ [lo; 0%nat])))%Z ->
  exists j K3, Inv (rev K3) /\ (2 * fs (rev K3) = snd (fin (B0 ++ [lo; 0%nat])) + 1)%Z /\ length K3 = length B0 + 1 /\
    potD 1 (rev K3) <= mvn (length B0) P0 /\
    forall l n r, cfgR l n (enc (2 :: B0)) (tc (tailOf lo) *> [S0]^^1 *> fzV ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind p' g r).
Proof.
  intros Hlo HS1 HS2 HS3 HS4.
  destruct (preV_core [] B0 lo 1 P0 ltac:(constructor) Hlo ltac:(lia) HS1 HS2)
    as (j & l & K1c & B' & lo' & Hl & B1 & B2 & B3 & B4 & EM & R1).
  rewrite <- B2 in HS3, HS4.
  destruct (dn_vA l K1c P0 Hl B1 HS3 HS4 B4) as (I1 & I2 & I3).
  set (m1 := 2 * length K1c * P0 + 4 * (length K1c + 1)) in *.
  destruct (preV00 (rev K1c ++ [l + 2]) m1 I1 I3) as (j2 & K2c & B2' & lo2' & C1 & C2 & C3 & C4 & EM2 & R2).
  assert (LK2 : length K2c = length K1c + 1) by (rewrite C3, length_app, length_rev; cbn [length]; lia).
  assert (C5 : (6 <= fst (st (0%nat :: 0%nat :: K2c)))%Z) by (rewrite C2, I2; cbn [fst]; clear - HS4; lia).
  destruct (dn_vB K2c m1 C1 C5 C4) as (J1 & [J2 J2'] & J3).
  set (m2 := 2 * length K2c * m1 + 4 * (length K2c + 1)) in *.
  destruct (preP2 (rev K2c) m2 t1 J1 J3) as (j3 & K3 & D3 & E1 & E2 & E3 & E4 & E5 & R3).
  destruct (dn_vC K3 m2 E1 E4) as (F1 & F2 & F3).
  exists (j3 + 1 + (1 + j2) + (1 + j)), K3. split; [exact F1|].
  split; [rewrite F2, E2, <- B2; rewrite C2, I2 in J2'; cbn [snd fst] in J2'; lia|].
  split; [rewrite E3, length_rev; lia|].
  split.
  { assert (LK3 : length K3 = length K2c) by (rewrite E3, length_rev; reflexivity).
    unfold mvn. subst m2 m1. rewrite LK3, LK2, B3 in F3. replace (length B0 + 2) with (length B0 + 1 + 1) by lia. exact F3. }
  intros l0 n r. cbn [app] in R1, EM.
  eapply evstep_trans; [apply R1|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S1] *> rs (T1 :: T0 :: T1 :: Y) ([S0]^^(N + g) *> r)) EM) as RC.
  cbn [vdg vT vc] in RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  change (tc t1 *> [S1] *> rs (T1 :: T0 :: T1 :: Y) ([S0]^^(N + g) *> r))
    with (tc t11 *> [S0]^^1 *> mk6 *> [S0]^^0 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)).
  eapply evstep_trans; [apply R2|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j2 + (3 + (3 * j + n))) (rs (T1 :: Y) ([S0]^^(N + g) *> r)) EM2) as RC2.
  eapply evstep_trans; [apply progress_evstep; exact RC2|].
  eapply evstep_trans; [apply R3|].
  eapply evstep_trans; [apply progress_evstep; exact (wake_touch D3 K3 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j2) + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j2 + (3 + (3 * j + n)))))) by lia.
  apply evstep_refl.
Qed.
Theorem frozen_V_g1_law_hd h X : h <= 1 -> X <> [] -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mvn (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mvn (2 * length X) (length X) + 1) + 12 * length X + 3 <= 6 * Lp p' ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - 1) - 1 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mvn (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^1 *> fzV ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind p' g r).
Proof.
  intros Hh HX HE HS HR. destruct (snoc_ex X HX) as (u & y & EX).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  assert (ED : [h] ++ dg X ++ [0] = ([h] ++ dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length ([h] ++ dg u ++ [phi_ y]) = 2 * length X).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (frzV_core ([h] ++ dg u ++ [phi_ y]) (plo y) (length X) (plo_le y) S1 S2
              ltac:(h01 h; lia) ltac:(h01 h; lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] (rev K3) (mvn (2 * length X) (length X)) (length X) (or_introl eq_refl) eq_refl F1 F4
              ltac:(rewrite length_rev; (clear - F3;lia)) LX ltac:(h01 h; (clear - F2 HS S4;lia))) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; (clear - A4 F2 S3 S4;lia)|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p' - 3) with (c + (6 * Lp p' - 3 - c)) at 1 by lia. rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
Theorem frozen_V_g1_law_nil X : 2 <= length X -> (12 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mvn (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mvn (2 * length X - 1) (length X) + 1) + 32 * length X + 3 <= 6 * Lp p' ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - 1) - 1 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mvn (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^1 *> fzV ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehind p' g r).
Proof.
  intros LX HE HS HR. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (snoc_ex X HX) as (u & y & EX).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  assert (ED : dg X ++ [0] = (dg u ++ [phi_ y]) ++ [plo y; 0]) by (rewrite EX, dg_snoc, <- !app_assoc; reflexivity).
  rewrite ED in S1, S2, S3, S4. pose proof (p4pos (length X)) as HP4.
  assert (LB : length (dg u ++ [phi_ y]) = 2 * length X - 1).
  { rewrite EX, !length_app, dg_len. cbn [length]. lia. }
  destruct (frzV_core (dg u ++ [phi_ y]) (plo y) (length X) (plo_le y) S1 S2 ltac:(lia) ltac:(lia)) as (j & K3 & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c tE (rev K3) (mvn (2 * S (length X') - 1) (S (length X'))) (length X') (or_introl eq_refl) F1 F4
              ltac:(rewrite length_rev; lia) ltac:(lia) ltac:(lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [(clear - A3 LX;lia)|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; h01 h; (clear - A4 F2 S3 S4;lia)|]. split; [lia|].
  intros l0 n r. rewrite EX. unfold regV, vbody, vtail. rewrite removelast_snoc, last_snoc.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (6 * Lp p' - 3) with (c + (6 * Lp p' - 3 - c)) at 1 by (clear - A5 HR LX;lia). rewrite zsplit.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End FrzV.
End lin3e107_frzv.

Module lin3e51_vbf.
Import lin3r_round lin3k_phi lin3b1_jump lin3e51_blife lin3e51_wakef.
Local Open Scope N_scope.
Lemma fzr_split p : (2 <= p)%nat -> exists Y, Tp :: T1 :: Y = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) /\ fzr p = T0 :: T1 :: Y.
Proof.
  intro Hp. pose proof (fzr_eq p) as E. pose proof (lin3c1_entry.Lp_ge5 (p - 1) ltac:(lia)) as HL.
  assert (ELp : Lp p = (4 * Lp (p - 1) + 1)%nat) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
  unfold phiO in E |- *.
  replace (2 * Lp p - 1 =? 0)%nat with false in E by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p)%nat with false in E by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp (p - 1) - 2 =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp (p - 1) - 2 <=? Lp (p - 1))%nat with false by (symmetry; apply Nat.leb_gt; lia).
  assert (EB : blk p (2 * Lp p - 1 - Lp p - 1) = lin3k_phi.pA :: blk (p - 1) (2 * Lp (p - 1) - 2 - Lp (p - 1) - 1)).
  { replace p with (S (p - 1)) at 1 by lia. rewrite (lin3k_phi.blkS_A (p - 1)) by lia. f_equal. f_equal. lia. }
  rewrite EB in E.
  set (w := blk (p - 1) (2 * Lp (p - 1) - 2 - Lp (p - 1) - 1)) in *.
  exists (T0 :: enc (dg w ++ [0%nat])). split; [reflexivity|].
  cbn [dg pdig app enc dt repeat] in E. injection E as E. exact E.
Qed.
Definition bneedV (p : nat) : N := 8 * lin3e0_fastphi.LpF (p - 1) + 1 - 3 * N.of_nat p.
Definition bchkV (p : nat) (g2 : N) : bool := (Nat.leb 3 p && Nat.eqb (fzcl p) (7 * p + 11) && (bneedV p <=? g2))%bool.
Lemma bchkV_ok p g2 : bchkV p g2 = true ->
  (3 <= p)%nat /\ bneedV p <= g2 /\ bneedV p + 3 * N.of_nat p = 8 * LpN (p - 1) + 1 /\
  exists Y, Tp :: T1 :: Y = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) /\ fzr p = T0 :: T1 :: Y /\
    (N.to_nat (bneedV p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9)%nat.
Proof.
  unfold bchkV. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.eqb_eq in H2. apply N.leb_le in H3.
  rewrite fzcl_eq in H2. destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  rewrite EF in H2. cbn [rl rtl] in H2.
  unfold bneedV in *. rewrite lin3e0_fastphi.LpF_eq in *. rewrite LpN_eq in *.
  pose proof (Lp_ge (p - 1)).
  split; [exact H1|]. split; [exact H3|]. split; [lia|].
  exists Y. split; [exact EY|]. split; [exact EF|]. cbn [rl rtl]. lia.
Qed.
End lin3e51_vbf.

Module lin3e107_sweep.
Import lin3b1_jump lin3e17_val lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e93_sweep lin3e107_frzv.
Local Open Scope nat_scope.
Definition mvnZ (n0 q : Z) : Z := (2 * (n0 + 1) * (2 * (n0 + 1) * (2 * n0 * q + 4 * (n0 + 1)) + 4 * (n0 + 2) + 1))%Z.
Lemma mvn_Z n0 q : mvnZ (Z.of_nat n0) (Z.of_nat q) = Z.of_nat (mvn n0 q). Proof. unfold mvnZ, mvn. lia. Qed.
Definition kOf (s : sst) : kd := let '(k, _, _, _) := s in k.
Definition pX (s : sst) (p : nat) : nat := if isV (kOf s) then p - 1 else p.
Definition bnX (s : sst) (p : nat) : N := if isV (kOf s) then bneedV p else bneed p.
Definition vfrzX (s : sst) (p : nat) (g2 : N) : option sst :=
  let '(k, Hd, q, Iv) := s in
  let L := lval Hd q Iv in let qz := Z.of_nat q in
  match k with
  | KE => vfrz (k, Hd, q, Iv) p g2
  | K1 => let room := Z.of_N (6 * LpN p) in
          if (bchk p g2 && Nat.eqb (bres Iv) 3)%bool then
            match Hd with
            | [hd] => if ((Z.of_nat hd <=? 1) && (8 <=? L) && (2 * L + 4 * (mfZ qz + 1) + 12 * qz + 40 <=? 8 * p4 q * (Z.of_nat hd + 1))
                          && (4 * (mfZ qz + 1) + 12 * qz + 18 <=? room))%Z
                      then Some (K1, [], S q, -2 * Iv - 34 + 8 * p4 q - (room - 6))%Z else None
            | _ => let F := (-2 * Iv - 34 + 4 * p4 q)%Z in let cb := (4 * (mfZ qz + 1) + 32 * qz + 8)%Z in
                   if ((1 <=? qz) && (8 <=? L) && (2 * L + 4 * (mfZ qz + 1) + 32 * qz + 36 <=? 8 * p4 q) && (cb + 6 <=? room))%Z
                   then (if (0 <=? F - cb)%Z then Some (K1, [0%nat], q, F - (room - 6))%Z
                         else if (F <? -5 * qz)%Z then Some (K1, [1%nat], q, F - (room - 6))%Z else None)
                   else None
            end
          else None
  | KV => let room := Z.of_N (6 * LpN (p - 1)) in
          if (bchkV p g2 && Nat.eqb (bres Iv) 1)%bool then
            match Hd with
            | [hd] => let m := mvnZ (2 * qz) qz in
                      if ((Z.of_nat hd <=? 1) && (1 <=? qz) && (12 <=? L) && (L + 8 * (m + 1) + 24 * qz <=? 4 * p4 q * (Z.of_nat hd + 1))
                          && (4 * (m + 1) + 12 * qz + 3 <=? room))%Z
                      then Some (KE, [], q, (- Iv - 1 + 4 * p4 q) / 2 - (room - 3))%Z else None
            | _ => let m := mvnZ (2 * qz - 1) qz in let F := ((- Iv - 1 + 2 * p4 q) / 2)%Z in let cb := (4 * (m + 1) + 32 * qz)%Z in
                   if ((2 <=? qz) && (12 <=? L) && (L + 8 * (m + 1) + 64 * qz <=? 4 * p4 q) && (cb + 3 <=? room))%Z
                   then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], (q - 1)%nat, F - (room - 3))%Z
                         else if (F <? -5 * (qz - 1))%Z then Some (KE, [1%nat], (q - 1)%nat, F - (room - 3))%Z else None)
                   else None
            end
          else None
  end.
Definition vobjX (s : sst) (o : sobj) : option sst :=
  match o with
  | OB p g2 => match vfrzX s p g2 with
               | Some s1 => match vtrain s1 (dtsN (pX s p)) with Some s2 => vend s2 false (g2 - bnX s p) | None => None end
               | None => None
               end
  | _ => vobj s o
  end.
Fixpoint vsweepX (s : sst) (os : list sobj) : option sst :=
  match os with [] => Some s | o :: t => match vobjX s o with Some s1 => vsweepX s1 t | None => None end end.
End lin3e107_sweep.

Module lin3e111_item.
Import lin3c3_marker lin3e51_sweepv lin3e93_sweep lin3e107_sweep.
Inductive item := XO (o : sobj) | XM (h : N).
Fixpoint itemsV (its : list item) (rr : side) : side :=
  match its with
  | [] => rr
  | XO o :: t => objsV [o] (itemsV t rr)
  | XM h :: t => mk6 *> [S0]^^(N.to_nat h) *> itemsV t rr
  end.
Definition vitemX (s : sst) (it : item) : option sst := match it with XO o => vobjX s o | XM h => vmk s h end.
Fixpoint vsweepY (s : sst) (its : list item) : option sst :=
  match its with [] => Some s | it :: t => match vitemX s it with Some s1 => vsweepY s1 t | None => None end end.
End lin3e111_item.
