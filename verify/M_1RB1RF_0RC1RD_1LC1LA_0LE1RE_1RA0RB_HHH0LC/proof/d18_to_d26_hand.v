(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds r_to_t_count s_frame_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d23_casc.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Local Open Scope nat_scope.
Definition s0N (P : nat) : N := (2 * LpN P - 2)%N.
Lemma s0N_eq P : s0N P = N.of_nat (2 * Lp P - 2).
Proof. unfold s0N. rewrite LpN_eq. pose proof (Lp_pos P). lia. Qed.
Lemma phiON_eq P s : phiON P (N.of_nat s) = phiO P s.
Proof. exact (f_equal fst (phiFN_eq (FO P tE) s)). Qed.
Definition wfold (K : list nat) (W : list rt) : list rt := fold_left (fun W t => wstep t W) K W.
Lemma tl0_app X W' : X <> [] -> tl0 (X ++ W') = tl0 X ++ W'.
Proof. destruct X as [|[] X]; [congruence| | |]; reflexivity. Qed.
Lemma wfold_app K : forall X W', X <> [] -> wfold K (X ++ W') = wfold K X ++ W'.
Proof.
  induction K as [|t K IH]; intros X W' HX; [reflexivity|]. cbn [wfold fold_left].
  change (fold_left (fun W t => wstep t W) K (wstep t (X ++ W'))) with (wfold K (wstep t (X ++ W'))).
  change (fold_left (fun W t => wstep t W) K (wstep t X)) with (wfold K (wstep t X)).
  unfold wstep. rewrite tl0_app by exact HX. rewrite app_comm_cons, app_assoc. apply IH.
  intro E. apply app_eq_nil in E as [_ E]. discriminate.
Qed.
Lemma forallb_le2 L : forallb (Nat.leb 2) L = true -> Forall (le 2) L.
Proof.
  intro H. apply Forall_forall. intros x Hx. apply (proj1 (forallb_forall _ _) H x) in Hx. apply Nat.leb_le. exact Hx.
Qed.
End lin3d23_casc.

Module lin3d18_lock.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_seeds lin3d18_frame lin3d18_comp.
Local Open Scope nat_scope.
Lemma Vreg_jump P n s0 s : s <= s0 -> s0 <= 2 * Lp P -> Vreg P (3 * (s0 - s) + n) s = Vreg P n s0.
Proof.
  intros H1 H2. unfold Vreg, UO.
  assert (HF : famOK (FO P t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO P t1) s0 HF ltac:(cbn [maxS]; lia)) as U0. pose proof (Ul_phi (FO P t1) s HF ltac:(cbn [maxS]; lia)) as U1.
  unfold encF in U0, U1. cbn [phiF fst snd] in U0, U1. rewrite U0, U1.
  pose proof (usedF_eq (FO P t1) s0 s0 HF ltac:(cbn [maxS]; lia) (le_n _)) as E0.
  pose proof (usedF_eq (FO P t1) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as E1.
  replace (s0 - s0) with 0 in E0 by lia. replace (s - s) with 0 in E1 by lia. lia.
Qed.
Lemma usedF_UO P s0 k : k <= s0 -> s0 <= 2 * Lp P ->
  Z.of_nat (usedF (FO P t1) s0 k) = (UO P t1 s0 - UO P t1 (s0 - k))%Z.
Proof.
  intros Hk Hs. unfold UO. assert (HF : famOK (FO P t1)) by (right; reflexivity).
  pose proof (phiF_iterC (FO P t1) s0 k HF ltac:(cbn [maxS]; lia) Hk) as HI.
  pose proof (Ul_iterC (FO P t1) _ _ _ _ _ _ HI) as HU. unfold encF in HU. cbn [phiF fst snd] in HU. lia.
Qed.
Lemma jump_then P s0 s l0 n g rr c' : s <= s0 -> s0 <= 2 * Lp P ->
  cfgR l0 (3 * (s0 - s) + n) (enc (phiO P s)) (tc t1 *> [S0]^^g *> rr) -[tm]->+ c' ->
  cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^(usedF (FO P t1) s0 (s0 - s) + g) *> rr) -[tm]->+ c'.
Proof.
  intros H1 H2 H. assert (HF : famOK (FO P t1)) by (right; reflexivity).
  destruct (phi_jump (FO P t1) s0 (s0 - s) g l0 n rr HF ltac:(cbn [maxS]; lia) ltac:(lia)) as [t [_ Ht]].
  replace (s0 - (s0 - s)) with s in Ht by lia. cbn [phiF fst snd] in Ht.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Ht)|]. exact H.
Qed.
Lemma Lp_odd n : exists j, Lp n = 2 * j + 1.
Proof. destruct n as [|n]; [exists 0; reflexivity|]. exists (2 * Lp n). cbn [Lp]. lia. Qed.
Theorem eA_mod4 n : Z.modulo (eAk n) 4 = 1%Z.
Proof.
  destruct n as [|n].
  - destruct level1 as (_ & _ & HA & _). rewrite HA. reflexivity.
  - pose proof (level_closed n) as H. cbn zeta in H. destruct H as (_ & _ & _ & HA & _). rewrite HA.
    pose proof (Lp_odd n) as [j Hj]. rewrite Hj, Nat2Z.inj_add, Nat2Z.inj_mul.
    replace (-53 - 178 * (Z.of_nat 2 * Z.of_nat j + Z.of_nat 1))%Z with (1 + 4 * (-58 - 89 * Z.of_nat j))%Z by lia.
    rewrite Z.mul_comm, Z.mod_add by lia. reflexivity.
Qed.
End lin3d18_lock.

Module lin3d25_comp.
Import lin3r_rules lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d18_even
 lin3d18_lock.
Local Open Scope nat_scope.
Definition Uout (P : nat) : Z := UO P t1 (2 * Lp P - 2).
Definition muZ (P : nat) : Z := Z.of_nat (2 * P + 3).
Definition cA (P : nat) : Z := (delta P - beta (FO P t1))%Z.
Definition Hblank (P : nat) (e : Z) (g h : nat) : Z :=
  (-4 * e + beta (FO P t1) + gterm g + (2 ^ muZ P - delta P - Uout P) + Z.of_nat h)%Z.
Definition nextm (P : nat) (e : Z) (g : nat) (H : Z) : Z := (4 * e + (H - 2 ^ muZ P) + cA P - gterm g)%Z.
Lemma nextm_Hblank P e g h : nextm P e g (Hblank P e g h) = (Z.of_nat h - Uout P)%Z.
Proof. unfold nextm, Hblank, cA. lia. Qed.
Theorem comp_law_exact P s g l0 n Y N s2 u2 h r : 1 <= P ->
  1 <= s <= 2 * Lp P -> g <= 3 ->
  roundT (enc (phiO P s)) t1 = Some (enc (phiO P (s - 1)), t1, 4) ->
  mk1 (enc (phiO P s)) g = Some (Y, t1, 4) ->
  iterC N Y t1 = Some (enc (phiO (S P) s2), t1, u2) -> s2 <= 2 * Lp (S P) ->
  exists H, Z.of_nat H = Hblank P (Z.of_nat g - UO P t1 s) g h /\
    cfgR l0 n (enc (phiO P s)) (tc t1 *> [S0]^^g *> mk6 *> [S0]^^H *> r)
      -[tm]->+
    cfgR (lin3s_shed.shed_base l0 (3 + (3 * s2 + (3 * N + (3 + n))))) 2 (enc (phiO P (2 * Lp P - 2)))
         (tc t1 *> [S0]^^h *> r) /\
    (Z.of_nat ((3 * s2 + (3 * N + (3 + n))) + 7) - Vreg P n s
       = -3 * (M1pos P n s g - Vreg P n s) + Fc P + gterm g)%Z.
Proof.
  intros HP Hs Hg HR HM HI Hs2.
  destruct (contact_end P s _ _ HR ltac:(lia)) as (W & K & HX & HsW).
  destruct P as [|p]; [lia|].
  destruct (shed_margin (S p) t1 h l0 (3 * s2 + (3 * N + (3 + n))) r (or_intror eq_refl) ltac:(lia)) as (c & Hsh & Hc).
  set (H := 4 + (u2 + (usedF (FO (S (S p)) t1) s2 s2 + (c + h)))).
  pose proof (mk1_cells W K g Y HsW Hg ltac:(rewrite <- HX; exact HM)) as HC. rewrite <- HX in HC.
  destruct (marker_t1 W K g l0 n r HsW Hg) as (Y' & HM' & _ & HQ & _).
  rewrite <- HX in HM', HQ. rewrite HM in HM'. inversion HM'; subst Y'. clear HM'.
  pose proof (Ul_contact (S p) (enc (phiO (S p) s)) Y g (ndig_phiO (S p) s) HQ HC) as HU.
  pose proof (Ul_iterC (FO (S (S p)) t1) _ _ _ _ _ _ HI) as HU2.
  pose proof (iterC_cells _ _ _ _ _ _ HI) as HC2.
  assert (HF : famOK (FO (S (S p)) t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO (S (S p)) t1) s2 HF ltac:(cbn [maxS]; lia)) as HU3. unfold encF in HU3. cbn [phiF fst snd] in HU3.
  pose proof (usedF_eq (FO (S (S p)) t1) s2 s2 HF ltac:(cbn [maxS]; lia) (le_n _)) as HE.
  replace (s2 - s2) with 0 in HE by lia.
  exists H. split.
  - unfold H, Hblank, Uout, muZ, UO. unfold UO in Hc.
    replace (Z.of_nat (2 * S p + 3)) with (Z.of_nat (2 * S p + 3)) in Hc by reflexivity.
    unfold gterm. rewrite !Nat2Z.inj_add. lia.
  - split.
    + destruct (marker_t1 W K g l0 n ([S0]^^(u2 + (usedF (FO (S (S p)) t1) s2 s2 + (c + h))) *> r) HsW Hg)
        as (Y' & HM' & Hst & _).
      rewrite <- HX in HM', Hst. rewrite HM in HM'. inversion HM'; subst Y'. clear HM'.
      unfold H. rewrite (zeros_split 4). eapply progress_evstep_trans; [exact Hst|].
      destruct (iterC_steps _ _ _ _ _ _ l0 (3 + n) (usedF (FO (S (S p)) t1) s2 s2 + (c + h)) r HI) as [t1' [_ Ht1]].
      eapply evstep_trans; [apply (without_counter _ _ _ _ Ht1)|].
      destruct (phi_jump (FO (S (S p)) t1) s2 s2 (c + h) l0 (3 * N + (3 + n)) r HF ltac:(cbn [maxS]; lia) (le_n _))
        as [t2 [_ Ht2]].
      replace (s2 - s2) with 0 in Ht2 by lia. cbn [phiF fst snd] in Ht2.
      eapply evstep_trans; [apply (without_counter _ _ _ _ Ht2)|].
      apply progress_evstep. exact Hsh.
    + unfold Vreg, M1pos, gterm, Fc, UO. rewrite !cellsFO in *. cbn [tlen tc length] in *.
      lia.
Qed.
Theorem comp_exact_even P s0 (e : Z) l0 n h r : 1 <= P -> s0 <= 2 * Lp P -> (0 <= UO P t1 s0 + e)%Z ->
  (e <= - Tthr P)%Z -> Z.even e = true ->
  exists G H m, Z.of_nat G = (UO P t1 s0 + e)%Z /\ Z.of_nat H = Hblank P e 0 h /\
    cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G *> mk6 *> [S0]^^H *> r) -[tm]->+
    cfgR (lin3s_shed.shed_base l0 m) 2 (enc (phiO P (2 * Lp P - 2))) (tc t1 *> [S0]^^h *> r) /\
    (Z.of_nat (m + 4) - Vreg P n s0 = -3 * e + Fc P)%Z.
Proof.
  intros HP Hs0 HG Hc Hev.
  assert (Hneg : (e < 0)%Z) by (unfold Tthr, lin3d14_kappa.e in Hc; lia).
  destruct (first_contact P t1 s0 e (or_intror eq_refl) Hs0 Hneg HG) as (s & Hs & Hg & HU1 & HR).
  set (g := Z.to_nat (UO P t1 s + e)).
  assert (Hgz : Z.of_nat g = (UO P t1 s + e)%Z) by (unfold g; rewrite Z2Nat.id; lia).
  assert (Hused : Z.of_nat (usedF (FO P t1) s0 (s0 - s)) = (UO P t1 s0 - UO P t1 s)%Z)
    by (rewrite usedF_UO by lia; replace (s0 - (s0 - s)) with s by lia; reflexivity).
  assert (HV := Vreg_jump P n s0 s ltac:(lia) Hs0).
  destruct (Ul_phiO_mod4 P t1 s (or_intror eq_refl) ltac:(lia)) as [k Hk].
  assert (Hg02 : g = 0 \/ g = 2).
  { apply Z.even_spec in Hev. destruct Hev as [j Hj]. unfold UO in Hgz. lia. }
  destruct (even_reentry P s g HP ltac:(lia) Hg02 ltac:(lia) HR) as (Y & N & s2 & u2 & HM & Hs2 & HI).
  destruct (comp_law_exact P s g l0 (3 * (s0 - s) + n) Y N s2 u2 h r HP ltac:(lia) ltac:(lia) HR HM HI Hs2)
    as (H & HH & Hrun & Hpos).
  set (m := 3 + (3 * s2 + (3 * N + (3 + (3 * (s0 - s) + n))))).
  exists (usedF (FO P t1) s0 (s0 - s) + g), H, m.
  split; [rewrite Nat2Z.inj_add, Hused, Hgz; lia|].
  split.
  { rewrite HH. replace (Z.of_nat g - UO P t1 s)%Z with e by lia. unfold Hblank.
    assert (gterm g = gterm 0) by (destruct Hg02 as [-> | ->]; reflexivity). lia. }
  split; [apply jump_then; [lia | lia | exact Hrun]|].
  unfold m. rewrite <- HV.
  replace (Z.of_nat (3 + (3 * s2 + (3 * N + (3 + (3 * (s0 - s) + n)))) + 4))
    with (Z.of_nat (3 * s2 + (3 * N + (3 + (3 * (s0 - s) + n))) + 7)) by lia.
  rewrite Hpos. unfold M1pos, Vreg. assert (gterm g = 0%Z) by (destruct Hg02 as [-> | ->]; reflexivity).
  unfold Vreg, M1pos in *. lia.
Qed.
End lin3d25_comp.

Module lin3d25_train.
Import lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_comp lin3d25_comp.
Local Open Scope nat_scope.
Fixpoint trainR (Hs : list nat) (r : side) : side :=
  match Hs with [] => r | H :: Hs' => mk6 *> [S0]^^H *> trainR Hs' r end.
Definition stepm (P : nat) (e : Z) (H : nat) : Z := nextm P e 0 (Z.of_nat H).
Lemma stepm_eq P e H : stepm P e H = (4 * e + (Z.of_nat H - 2 ^ muZ P) + cA P)%Z.
Proof. unfold stepm, nextm. change (gterm 0) with 0%Z. lia. Qed.
Fixpoint TrainOK (P : nat) (e : Z) (Hs : list nat) : Prop :=
  match Hs with
  | [] => True
  | H :: Hs' => (e <= - Tthr P)%Z /\ Z.even e = true /\ (0 <= stepm P e H + Uout P)%Z /\ TrainOK P (stepm P e H) Hs'
  end.
Definition Kturn (P : nat) : Z := (2 ^ muZ P - delta P)%Z.
End lin3d25_train.

Module lin3d26_debris.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d25_comp.
Local Open Scope nat_scope.
Lemma Ul_top p : 1 <= p -> (UO p t1 (2 * Lp p - 1) = 2 ^ muZ p - delta p)%Z.
Proof.
  intro Hp. pose proof (Lp_ge5 p Hp) as Hl. unfold UO, muZ.
  pose proof (Ul_phi (FO p t1) (2 * Lp p - 1) ltac:(cbn; right; reflexivity) ltac:(cbn [maxS]; lia)) as H1.
  unfold encF, phiF in H1. cbn [fst snd] in H1. rewrite H1.
  pose proof (usedF_eq (FO p t1) (2 * Lp p - 1) (2 * Lp p - 1) ltac:(cbn; right; reflexivity) ltac:(cbn [maxS]; lia) (le_n _)) as E.
  replace (2 * Lp p - 1 - (2 * Lp p - 1)) with 0 in E by lia.
  rewrite !cellsF_dsum in E. cbn [phiF fst snd] in E. rewrite !len_phiO, dsum_phiO0 in E.
  assert (Hd : dsum (phiO p (2 * Lp p - 1)) + 1 = 2 + SW (S p)).
  { unfold phiO. replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - (1 + 1)) by lia.
    change (SW (S p)) with (SW (1 + p)). rewrite (SW_arun 1 p) by lia. cbn [dsum]. rewrite dsum_app. cbn [dsum]. lia. }
  pose proof (Lp_Z p) as L. rewrite pow4_pow2 in L.
  replace (2 * Z.of_nat (S p))%Z with (Z.of_nat (2 * p + 3) - 1)%Z in L by lia.
  replace (2 ^ Z.of_nat (2 * p + 3))%Z with (2 * 2 ^ (Z.of_nat (2 * p + 3) - 1))%Z
    by (rewrite <- Z.pow_succ_r by lia; f_equal; lia).
  unfold delta. lia.
Qed.
Theorem shed_len p : 1 <= p ->
  (2 ^ muZ p - delta p - Uout p + Z.of_nat (cellsF (FO (S p) t1) 0) = 12 + Z.of_nat (cellsF (FO p t1) (2 * Lp p - 2)))%Z.
Proof.
  intro Hp. destruct (shed_out_split p) as (Y & HY1 & HY2). pose proof (Lp_ge5 p Hp) as Hl.
  destruct (conjO p (2 * Lp p - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1.
  pose proof (roundT_cells _ _ _ _ _ (shedO (S p) t1)) as C2.
  pose proof (Ul_round (FO p t1) _ _ _ _ _ Hc) as U1.
  pose proof (Ul_top p Hp) as U2. unfold UO in U2.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold Uout, UO. rewrite !cellsFO. lia.
Qed.
Theorem kap_eq P : 1 <= P -> (Vreg P 2 (2 * Lp P - 2) + Fc P - 3 - 2 ^ muZ P = - cA P)%Z.
Proof.
  intro HP. pose proof (shed_len P HP) as E. unfold Vreg, Fc, cA. fold (Uout P). unfold Uout in *. lia.
Qed.
Lemma ls_app' l A B : ls l (A ++ B) = ls (ls l B) A.
Proof. induction A as [|t A IH]; [reflexivity|]. cbn [app ls]. rewrite IH. reflexivity. Qed.
Lemma shed_base_ls l m : lin3s_shed.shed_base l m = ls l [2; 3 + m].
Proof. unfold lin3s_shed.shed_base. cbn [ls]. cbn [lpow]. reflexivity. Qed.
Fixpoint dstk (Ms : list nat) : list nat := match Ms with [] => [] | m :: Ms' => dstk Ms' ++ [2; 3 + m] end.
Lemma dstk_ge2 Ms : Forall (le 2) (dstk Ms).
Proof.
  induction Ms as [|m Ms IH]; cbn [dstk]; [constructor|].
  apply Forall_app. split; [exact IH|]. constructor; [lia|constructor; [lia|constructor]].
Qed.
End lin3d26_debris.

Module lin3d26_walk.
Import lin3r_rules lin3r_round lin3c3_marker lin3d25_train lin3d26_debris.
Definition fw := lin3w_episodes.fw.
Lemma fw_app K1 K2 W : fw (K1 ++ K2) W = fw K2 (fw K1 W).
Proof. unfold fw, lin3w_episodes.fw. rewrite fold_left_app. reflexivity. Qed.
Lemma fw_cons t K W : fw (t :: K) W = fw K (wstep t W).
Proof. reflexivity. Qed.
Fixpoint body (Ms : list nat) (W : list rt) : list rt :=
  match Ms with [] => tl0 W | m :: Ms' => repeat Tp m ++ T1 :: T0 :: body Ms' W end.
Theorem fw_dstk Ms : forall m W, fw (dstk (m :: Ms)) W = repeat Tp (S m) ++ T1 :: T0 :: body Ms W.
Proof.
  induction Ms as [|m' Ms IH]; intros m W.
  - reflexivity.
  - replace (dstk (m :: m' :: Ms)) with (dstk (m' :: Ms) ++ [2%nat; (3 + m)%nat]) by reflexivity.
    rewrite fw_app, IH. cbn [fw lin3w_episodes.fw fold_left].
    unfold wstep. replace (2 - 2)%nat with 0%nat by lia. replace (3 + m - 2)%nat with (S m) by lia.
    cbn [repeat app tl0]. reflexivity.
Qed.
Lemma rs_body Ms W r : mk6 *> rs (body Ms W) r = trainR (map S Ms) (mk6 *> rs (tl0 W) r).
Proof.
  induction Ms as [|m Ms IH]; [reflexivity|].
  cbn [body map trainR]. rewrite rs_repP. cbn [rs rc].
  rewrite <- IH. f_equal.
  change ([1;1;1] *> [1;1;1] *> rs (body Ms W) r) with (mk6 *> rs (body Ms W) r).
  change ([0;1;1;1] *> [1;1;1] *> rs (body Ms W) r) with (0 >> mk6 *> rs (body Ms W) r).
  rewrite zeros_snoc. reflexivity.
Qed.
Theorem fw_dstk_rs m Ms W r :
  rs (fw (dstk (m :: Ms)) W) r = [S0]^^(2 + m) *> trainR (map S Ms) (mk6 *> rs (tl0 W) r).
Proof.
  rewrite fw_dstk, rs_repP. cbn [rs rc]. rewrite <- rs_body.
  change ([0;1;1;1] *> [1;1;1] *> rs (body Ms W) r) with (0 >> mk6 *> rs (body Ms W) r).
  rewrite zeros_snoc. reflexivity.
Qed.
Theorem walk_stack K : Forall (le 2) K -> forall K' W l r, lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr l (K ++ K') W r -[tm]->* lin3w_wipe.CHr l K' (fw K W) r.
Proof.
  induction K as [|t K IH]; intros HK K' W l r HW.
  - apply evstep_refl.
  - inversion HK as [|? ? Ht HK']; subst. cbn [app].
    eapply evstep_trans; [apply lin3w_wipe.walk_step_r; [exact Ht | exact HW]|].
    rewrite fw_cons. apply IH; [exact HK'|]. apply lin3w_wipe.startsPO'_wstep. exact Ht.
Qed.
Lemma tl0_app Pre V : Pre <> [] -> tl0 (Pre ++ V) = tl0 Pre ++ V.
Proof. destruct Pre as [|[] Pre]; intro H; [contradiction| reflexivity | reflexivity | reflexivity]. Qed.
End lin3d26_walk.

Module lin3d27_death.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d18_frame lin3d18_late lin3d25_comp lin3d25_train
 lin3d26_debris.
Local Open Scope nat_scope.
Fixpoint Kd (q : nat) : Z :=
  match q with O => 0%Z | S O => 8%Z | S (S p as q') => (Kturn q' + Kd q')%Z end.
Fixpoint Mdeath (q n : nat) : list nat :=
  match q with
  | O => []
  | S O => [3 + (3 * (2 * Lp 1 - 2) + n)]
  | S (S p as q') => (3 + (3 * (2 * Lp q - 2) + n)) :: Mdeath q' 2
  end.
Definition Ddeath : list Sym := [S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S1;S0;S1;S1].
Lemma CHr_ls l A K W R : lin3w_wipe.CHr (ls l A) K W R = lin3w_wipe.CHr l (K ++ A) W R.
Proof. unfold lin3w_wipe.CHr. rewrite lin3d26_debris.ls_app'. reflexivity. Qed.
Lemma usedF_T P s k : usedF (FO P tE) s k = usedF (FO P t1) s k.
Proof. unfold usedF, cellsF, encF. cbn [phiF fst snd tlen]. lia. Qed.
Lemma UO_tail P T : T = tE \/ T = t1 -> UO P T (2 * Lp P - 2) = Uout P.
Proof.
  intros [-> | ->]; [|reflexivity]. unfold Uout, UO. set (s := 2 * Lp P - 2).
  pose proof (Ul_phi (FO P tE) s ltac:(left; reflexivity) ltac:(cbn [maxS]; lia)) as H1.
  pose proof (Ul_phi (FO P t1) s ltac:(right; reflexivity) ltac:(cbn [maxS]; lia)) as H2.
  unfold encF, phiF in H1, H2. cbn [fst snd] in H1, H2. rewrite H1, H2, usedF_T. reflexivity.
Qed.
Lemma life_out T q l0 n g r : T = tE \/ T = t1 -> 1 <= q ->
  exists u, Z.of_nat u = Uout q /\
  cfgR l0 n (enc (phiO q (2 * Lp q - 2))) (tc T *> [S0]^^(u + g) *> r) -[tm]->*
  cfgR l0 (3 * (2 * Lp q - 2) + n) (enc (phiO q 0)) (tc T *> [S0]^^g *> r).
Proof.
  intros HF Hq. pose proof (Lp_pos q).
  exists (usedF (FO q T) (2 * Lp q - 2) (2 * Lp q - 2)). split.
  - rewrite <- (UO_tail q T HF). symmetry. exact (Ul_phi (FO q T) (2 * Lp q - 2) HF ltac:(cbn [maxS]; lia)).
  - destruct (phi_jump (FO q T) (2 * Lp q - 2) (2 * Lp q - 2) g l0 n r HF ltac:(cbn [maxS]; lia) (le_n _))
      as [t [_ Ht]].
    replace (2 * Lp q - 2 - (2 * Lp q - 2)) with 0 in Ht by lia. cbn [phiF fst snd] in Ht.
    exact (without_counter _ _ _ _ Ht).
Qed.
Lemma life_drop T p l0 n G r : T = tE \/ T = t1 -> 1 <= p ->
  (0 <= Z.of_nat G - Uout (S p) - Kturn p + Uout p)%Z ->
  exists G2, Z.of_nat G2 = (Z.of_nat G - Uout (S p) - Kturn p + Uout p)%Z /\
    cfgR l0 n (enc (phiO (S p) (2 * Lp (S p) - 2))) (tc T *> [S0]^^G *> r) -[tm]->+
    cfgR (lin3s_shed.shed_base l0 (3 + (3 * (2 * Lp (S p) - 2) + n))) 2
         (enc (phiO p (2 * Lp p - 2))) (tc T *> [S0]^^G2 *> r).
Proof.
  intros HT Hp HG. pose proof (Z2Nat.id _ HG) as EG.
  set (G2 := Z.to_nat (Z.of_nat G - Uout (S p) - Kturn p + Uout p)) in EG.
  destruct (shed_margin p T G2 l0 (3 * (2 * Lp (S p) - 2) + n) r HT Hp) as (c & Hsh & Hc).
  fold (UO p T (2 * Lp p - 2)) in Hc. rewrite (UO_tail p T HT) in Hc.
  destruct (life_out T (S p) l0 n (c + G2) r HT ltac:(lia)) as (u & Hu & Hlife).
  replace (u + (c + G2)) with G in Hlife by (unfold Kturn, muZ in EG; lia).
  exists G2. split; [exact EG|]. eapply evstep_progress_trans; eassumption.
Qed.
Lemma Kturn_nonneg p : 1 <= p -> (0 <= Kturn p)%Z.
Proof.
  intro Hp. pose proof (lin3d26_debris.Ul_top p Hp) as U.
  pose proof (UO_nonneg p t1 (2 * Lp p - 1) (or_intror eq_refl) ltac:(lia)) as N.
  unfold Kturn. rewrite <- U. exact N.
Qed.
Lemma Kd_nonneg q : (0 <= Kd q)%Z.
Proof.
  induction q as [|q IH]; [cbn; lia|]. destruct q as [|q]; [cbn; lia|].
  change (Kd (S (S q))) with (Kturn (S q) + Kd (S q))%Z. pose proof (Kturn_nonneg (S q) ltac:(lia)). lia.
Qed.
Theorem death_cascade T D (HT : T = tE \/ T = t1)
    (finish : forall l K r, cfgR (ls l K) 5 [T1;T0;T0] (tc T *> [S0]^^4 *> r) -[tm]->+
       lin3w_wipe.CHr l K (repeat Tp 7) (D *> r))
 q : 1 <= q -> forall l0 n G r, (Kd q <= Z.of_nat G - Uout q)%Z ->
  exists g', Z.of_nat g' = (Z.of_nat G - Uout q - Kd q)%Z /\
    cfgR l0 n (enc (phiO q (2 * Lp q - 2))) (tc T *> [S0]^^G *> r) -[tm]->+
    lin3w_wipe.CHr l0 (dstk (Mdeath q n)) (repeat Tp 7) (D *> [S0]^^g' *> r).
Proof.
  induction q as [|q IH]; intro Hq; [lia|].
  destruct q as [|p]; intros l0 n G r HG.
  - cbn [Kd] in HG |- *.
    pose proof (Z2Nat.id (Z.of_nat G - Uout 1 - 8) ltac:(lia)) as Eg.
    set (g' := Z.to_nat (Z.of_nat G - Uout 1 - 8)) in Eg.
    destruct (life_out T 1 l0 n (4 + (4 + g')) r HT ltac:(lia)) as (u & Hu & Hlife).
    replace (u + (4 + (4 + g'))) with G in Hlife by lia.
    destruct (shed_out_split 0) as (Y & HY1 & HY2).
    assert (Hc : roundT (Tp :: T1 :: Y) T = Some (enc (phiO 0 0), T, 4)).
    { rewrite HY2. destruct HT as [-> | ->]; reflexivity. }
    set (m := 3 * (2 * Lp 1 - 2) + n) in *.
    exists g'. split; [exact Eg|]. eapply evstep_progress_trans; [exact Hlife|].
    rewrite !zeros_add. eapply progress_trans; [apply (shedO_machine 1 T l0 m)|].
    rewrite HY1. eapply progress_trans; [exact (shedT_sound l0 (3 + m) Y _ T T 4 _ Hc)|].
    eapply progress_trans.
    + exact (roundT_sound _ _ _ _ _ (lin3s_shed.shed_base l0 (3 + m)) 2 _ (round_22 [0] T)).
    + rewrite lin3d26_debris.shed_base_ls.
      exact (finish l0 [2; 3 + (3 + m)] ([S0]^^g' *> r)).
  - change (Kd (S (S p))) with (Kturn (S p) + Kd (S p))%Z in HG |- *.
    pose proof (Kd_nonneg (S p)).
    pose proof (UO_nonneg (S p) t1 (2 * Lp (S p) - 2) (or_intror eq_refl) ltac:(lia)) as HU.
    fold (Uout (S p)) in HU.
    destruct (life_drop T (S p) l0 n G r HT ltac:(lia) ltac:(lia)) as (G2 & EG & Hdrop).
    destruct (IH ltac:(lia) (lin3s_shed.shed_base l0 (3 + (3 * (2 * Lp (S (S p)) - 2) + n))) 2 G2 r
                 ltac:(lia)) as (g' & Hg' & Hrun).
    rewrite lin3d26_debris.shed_base_ls, CHr_ls in Hrun.
    exists g'. split; [lia|]. eapply progress_trans; [exact Hdrop | exact Hrun].
Qed.
Definition death_casc_exact := death_cascade t1 Ddeath (or_intror eq_refl)
  (fun l K r => lin3w_episodes.death_100_1 l K 3 r).
Lemma Mdeath_le2 q n : Forall (le 2) (dstk (Mdeath q n)).
Proof.
  revert n. induction q as [|q IH]; intro n; [constructor|]. destruct q as [|p].
  - cbn [Mdeath dstk app]. constructor; [lia | constructor; [lia | constructor]].
  - change (Mdeath (S (S p)) n) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + n)) :: Mdeath (S p) 2).
    cbn [dstk]. apply Forall_app. split; [apply IH | constructor; [lia | constructor; [lia | constructor]]].
Qed.
End lin3d27_death.

Module lin3d31_death.
Import lin3r_rules lin3t_round lin3d27_death.
Definition DdE : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1;S1;S1;S1;S1;S1].
Definition death_casc_E := death_cascade tE DdE (or_introl eq_refl)
  (fun l K r => lin3w_episodes.death_100_e l K 3 r).
End lin3d31_death.

Module lin3d31_child.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris
 lin3d27_death lin3d31_death.
Local Open Scope nat_scope.
Definition keyE (g : nat) : c7 := match g with 0 => c7_e0 | 1 => c7_e1 | 2 => c7_e2 | _ => c7_e3 end.
Lemma keyE_g g : g <= 3 -> c7g (keyE g) = g.
Proof. intro H. destruct g as [|[|[|[|g]]]]; try reflexivity. lia. Qed.
Lemma keyE_T g : c7T (keyE g) = tE.
Proof. destruct g as [|[|[|[|g]]]]; reflexivity. Qed.
Lemma frozen_ls' k l0 m s K : parentL l0 m s K <* rev (c7P k) = ls l0 (lin3c9_glue.c7toks k s ++ K ++ [O; 3 + m]).
Proof.
  unfold parentL. rewrite lin3c9_glue.c7P_ls.
  rewrite lin3c9_glue.base_ls, <- !lin3c9_glue.ls_app, app_assoc. reflexivity.
Qed.
Theorem bc_child P (rho k1 : N) gc W s K l0 n c R : 1 <= P -> (k1 <= rho)%N -> (rho <= LpN (S P) - 1)%N ->
  gc <= 3 ->
  enc (phiEN (S P) (rho - k1)) = Tp :: T1 :: W ->
  lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  cfgR l0 n (enc (phiEN (S P) rho))
    (tc tE *> [S0]^^(N.to_nat (usedFN (FE (S P) tE) rho k1) + gc) *> D7 (Vpl (S P)) (tc tE *> [S0]^^c *> R))
  -[tm]->+
  cfgR (ls l0 (lin3c9_glue.c7toks (keyE gc) s ++ K ++ [O; 3 + (3 * N.to_nat k1 + n)])) 2
       (enc (phiO P (2 * Lp P - 2))) (tc tE *> R).
Proof.
  intros HP Hk Hr Hg HY HW Hd.
  destruct (phi_jump_N (FE (S P) tE) rho k1 (usedFN (FE (S P) tE) rho k1 + N.of_nat gc) l0 n
              (D7 (Vpl (S P)) (tc tE *> [S0]^^c *> R)) (or_introl eq_refl) ltac:(cbn [maxSN]; lia) Hk
              ltac:(lia)) as [t [_ Hj]].
  cbn [phiFN fst snd] in Hj.
  replace (usedFN (FE (S P) tE) rho k1 + N.of_nat gc - usedFN (FE (S P) tE) rho k1)%N with (N.of_nat gc)
    in Hj by lia.
  rewrite Nat2N.id, HY in Hj.
  replace (N.to_nat (usedFN (FE (S P) tE) rho k1 + N.of_nat gc))
    with (N.to_nat (usedFN (FE (S P) tE) rho k1) + gc) in Hj by lia.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Hj)|].
  rewrite (Vpl_head P HP) in Hd |- *.
  pose proof (lin3c2_coll7 (keyE gc) l0 (3 * N.to_nat k1 + n) W s K _ tE _ tE c R HW Hd) as Hc.
  rewrite keyE_T, keyE_g in Hc by exact Hg. rewrite frozen_ls' in Hc. exact Hc.
Qed.
Fixpoint dgaps (q : nat) : list nat := match q with O => [] | S j => 6 * Lp (S j) :: dgaps j end.
Lemma Mdeath_cons p n : Mdeath (S p) n = (3 + (3 * (2 * Lp (S p) - 2) + n)) :: Mdeath p 2.
Proof. destruct p; reflexivity. Qed.
Lemma map_S_Mdeath q : map S (Mdeath q 2) = dgaps q.
Proof.
  induction q as [|q IH]; [reflexivity|]. rewrite Mdeath_cons. cbn [map dgaps]. rewrite IH.
  pose proof (Lp_pos (S q)). f_equal. lia.
Qed.
Lemma rs_tail m Ms W r :
  rs (repeat Tp m ++ T1 :: T0 :: lin3d26_walk.body Ms W) r =
  [S0]^^(S m) *> trainR (map S Ms) (mk6 *> rs (tl0 W) r).
Proof.
  rewrite rs_repP. cbn [rs rc]. rewrite <- lin3d26_walk.rs_body.
  change ([S0;S1;S1;S1] *> [S1;S1;S1] *> rs (lin3d26_walk.body Ms W) r) with (S0 >> mk6 *> rs (lin3d26_walk.body Ms W) r).
  rewrite zeros_snoc. reflexivity.
Qed.
Lemma trainR_app A B r : trainR (A ++ B) r = trainR A (trainR B r).
Proof. induction A as [|H A IH]; [reflexivity|]. cbn [app trainR]. rewrite IH. reflexivity. Qed.
Theorem child_resume P l0 Kp np G r : 2 <= P -> Forall (le 2) Kp -> (Kd P <= Z.of_nat G - Uout P)%Z ->
  exists g', Z.of_nat g' = (Z.of_nat G - Uout P - Kd P)%Z /\
  cfgR (ls l0 (Kp ++ [O; np])) 2 (enc (phiO P (2 * Lp P - 2))) (tc tE *> [S0]^^G *> r) -[tm]->+
  cfgR l0 np (lin3d23_casc.wfold Kp [Tp])
       ([S0]^^(6 * Lp P) *> trainR (dgaps (P - 1) ++ [6]) (DdE *> [S0]^^g' *> r)).
Proof.
  intros HP HK HG.
  destruct (death_casc_E P ltac:(lia) (ls l0 (Kp ++ [O; np])) 2 G r HG) as (g' & Hg' & Hrun).
  exists g'. split; [exact Hg'|].
  eapply progress_evstep_trans; [exact Hrun|].
  rewrite CHr_ls.
  eapply evstep_trans.
  { apply (lin3w_wipe.resume_parent l0 np Kp (dstk (Mdeath P 2)) (repeat Tp 7) _ (Mdeath_le2 P 2) HK eq_refl). }
  rewrite fold_left_app.
  destruct P as [|p]; [lia|]. rewrite Mdeath_cons.
  change (fold_left (fun W t => wstep t W) (dstk ((3 + (3 * (2 * Lp (S p) - 2) + 2)) :: Mdeath p 2)) (repeat Tp 7))
    with (lin3d26_walk.fw (dstk ((3 + (3 * (2 * Lp (S p) - 2) + 2)) :: Mdeath p 2)) (repeat Tp 7)).
  rewrite lin3d26_walk.fw_dstk. cbn [repeat app].
  change (Tp :: ?X) with ([Tp] ++ X).
  change (fold_left (fun W t => wstep t W) Kp ([Tp] ++ ?X)) with (lin3d23_casc.wfold Kp ([Tp] ++ X)).
  rewrite lin3d23_casc.wfold_app by discriminate.
  rewrite <- cfgR_is_cfgr_w. unfold cfgR, CHr. rewrite rs_app, rs_tail.
  change (tl0 [Tp; Tp; Tp; Tp; Tp; Tp; Tp]) with (repeat Tp 6). rewrite lin3w_episodes.rs_rep_nil.
  change ([Tp] ++ []) with [Tp].
  replace (S (3 + (3 * (2 * Lp (S p) - 2) + 2))) with (6 * Lp (S p)) by (pose proof (Lp_pos (S p)); lia).
  rewrite map_S_Mdeath, trainR_app. replace (S p - 1) with p by lia. cbn [trainR]. apply evstep_refl.
Qed.
Definition step : Type := (N * nat * nat * nat * N)%type.
Definition stepb (P : nat) (s G H : N) (st : step) : option N :=
  let '(k1, gc, k2, P2, s2) := st in
  if ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N then
    match iterC k2 (enc (phiON P (s - k1)) ++ dgt gc ++ [T0]) tE with
    | Some (Y, tE, u) =>
        if rts_eqb Y (enc (phiON P2 s2)) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N
        then Some (H - N.of_nat u)%N else None
    | _ => None
    end
  else None.
Definition finalb (P : nat) (s G : N) (st : step) : option (nat * N * nat) :=
  let '(k1, gc, k2, P2, s2) := st in
  if ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N then
    match iterC k2 (enc (phiON P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1 with
    | Some (Y, t1, u) => if rts_eqb Y (enc (phiON P2 s2)) then Some (P2, s2, u) else None
    | _ => None
    end
  else None.
Fixpoint chainb (P : nat) (s G : N) (Hs : list N) (cs : list step) (fin : step) : option (nat * N * nat) :=
  match Hs, cs with
  | H :: Hs', st :: cs' =>
      match stepb P s G H st with
      | Some G' => let '(_, _, _, P2, s2) := st in chainb P2 s2 G' Hs' cs' fin
      | None => None
      end
  | [], [] => finalb P s G fin
  | _, _ => None
  end.
Lemma DdE_ident X gc l0 n g r :
  cfgR l0 n X (tc tE *> [S0]^^gc *> DdE *> [S0]^^g *> r) =
  cfgR l0 n (X ++ dgt gc ++ [T0; T1; T0]) (tc t1 *> [S0]^^g *> r).
Proof.
  change (DdE *> [S0]^^g *> r) with (mk6 *> [S0;S1;S1;S1;S1;S1;S1;S1] *> [S0]^^g *> r).
  rewrite (mark_ident X tE gc (dgt gc ++ [T0]) tE l0 n _ eq_refl).
  unfold cfgR, CHr. rewrite !rs_app. cbn [rs rc tc]. reflexivity.
Qed.
Definition gapsN (q : nat) : list N := map (fun j => (6 * LpN j)%N) (rev (seq 1 q)).
Lemma dgaps_N q : dgaps q ++ [6] = map N.to_nat (gapsN q ++ [6%N]).
Proof.
  unfold gapsN. induction q as [|q IH]; [reflexivity|].
  rewrite seq_S, rev_app_distr. cbn [rev app map dgaps]. rewrite <- IH. f_equal.
  replace (1 + q) with (S q) by lia. rewrite LpN_eq. rewrite N2Nat.inj_mul, Nat2N.id. reflexivity.
Qed.
End lin3d31_child.

Module lin3m1_ucert.
Import Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3c3_marker lin3d25_comp lin3d25_train
 lin3d27_death lin3d31_death lin3d31_child List Arith Lia ZArith NArith Bool ListNotations.
Local Open Scope nat_scope.
Definition stepInc (st : step) : nat := let '(k1, gc, k2, P2, s2) := st in 3 * k2 + 3 * N.to_nat k1.
Definition chainInc (cs : list step) (fin : step) : nat := fold_right (fun st acc => stepInc st + acc) (stepInc fin) cs.
Lemma chainInc_cons st cs fin : chainInc (st :: cs) fin = stepInc st + chainInc cs fin.
Proof. reflexivity. Qed.
Lemma stepb_sound_u P s G H st G' l0 n rest : stepb P s G H st = Some G' ->
  let '(_, _, _, P2, s2) := st in
  cfgR l0 n (enc (phiON P s)) (tc tE *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat H) *> rest)
    -[tm]->* cfgR l0 (stepInc st + n) (enc (phiON P2 s2)) (tc tE *> [S0]^^(N.to_nat G') *> rest).
Proof.
  destruct st as [[[[k1 gc] k2] P2] s2]. unfold stepb, stepInc.
  destruct ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N eqn:Hc;
    [|discriminate].
  apply andb_prop in Hc as [Hc Hu]. apply andb_prop in Hc as [Hk Hs].
  apply N.leb_le in Hk. apply N.leb_le in Hs. apply N.eqb_eq in Hu.
  destruct (iterC k2 (enc (phiON P (s - k1)) ++ dgt gc ++ [T0]) tE) as [[[Y [| | | |]] u]|] eqn:Hi;
    try discriminate.
  destruct (rts_eqb Y (enc (phiON P2 s2)) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N) eqn:Hb;
    [|discriminate].
  intro E. inversion E; subst G'. clear E.
  apply andb_prop in Hb as [Hb _]. apply andb_prop in Hb as [HY HuH].
  apply rts_eqb_eq in HY. subst Y. apply N.leb_le in HuH.
  destruct (phi_jump_N (FO P tE) s k1 G l0 n (mk6 *> [S0]^^(N.to_nat H) *> rest) (or_introl eq_refl)
              ltac:(cbn [maxSN]; lia) Hk ltac:(lia)) as [t [_ Hj]].
  cbn [phiFN fst snd] in Hj.
  replace (G - usedFN (FO P tE) s k1)%N with (N.of_nat gc) in Hj by lia. rewrite Nat2N.id in Hj.
  rewrite (mark_ident _ tE gc (dgt gc ++ [T0]) tE l0 _ _ eq_refl) in Hj.
  destruct (iterC_steps_b k2 _ tE _ tE u H l0 (3 * N.to_nat k1 + n) rest Hi HuH) as [t2 [_ Hi2]].
  replace (3 * k2 + 3 * N.to_nat k1 + n) with (3 * k2 + (3 * N.to_nat k1 + n)) by lia.
  eapply evstep_trans; [apply (without_counter _ _ _ _ Hj)|]. exact (without_counter _ _ _ _ Hi2).
Qed.
Lemma finalb_sound_u P s G st P' s' u l0 n g r : finalb P s G st = Some (P', s', u) ->
  cfgR l0 n (enc (phiON P s)) (tc tE *> [S0]^^(N.to_nat G) *> DdE *> [S0]^^(u + g) *> r)
    -[tm]->* cfgR l0 (stepInc st + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r).
Proof.
  destruct st as [[[[k1 gc] k2] P2] s2]. unfold finalb, stepInc.
  destruct ((k1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s k1 + N.of_nat gc =? G))%N eqn:Hc;
    [|discriminate].
  apply andb_prop in Hc as [Hc Hu]. apply andb_prop in Hc as [Hk Hs].
  apply N.leb_le in Hk. apply N.leb_le in Hs. apply N.eqb_eq in Hu.
  destruct (iterC k2 (enc (phiON P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1) as [[[Y [| | | |]] u0]|] eqn:Hi;
    try discriminate.
  destruct (rts_eqb Y (enc (phiON P2 s2))) eqn:Hb; [|discriminate].
  intro E. inversion E; subst P' s' u. clear E. apply rts_eqb_eq in Hb. subst Y.
  destruct (phi_jump_N (FO P tE) s k1 G l0 n (DdE *> [S0]^^(u0 + g) *> r) (or_introl eq_refl)
              ltac:(cbn [maxSN]; lia) Hk ltac:(lia)) as [t [_ Hj]].
  cbn [phiFN fst snd] in Hj.
  replace (G - usedFN (FO P tE) s k1)%N with (N.of_nat gc) in Hj by lia. rewrite Nat2N.id in Hj.
  rewrite (DdE_ident (enc (phiON P (s - k1))) gc) in Hj.
  destruct (iterC_steps k2 _ t1 _ t1 u0 l0 (3 * N.to_nat k1 + n) g r Hi) as [t2 [_ Hi2]].
  replace (3 * k2 + 3 * N.to_nat k1 + n) with (3 * k2 + (3 * N.to_nat k1 + n)) by lia.
  eapply evstep_trans; [apply (without_counter _ _ _ _ Hj)|]. exact (without_counter _ _ _ _ Hi2).
Qed.
Theorem chainb_sound_u Hs : forall cs P s G fin P' s' u l0 n g r, chainb P s G Hs cs fin = Some (P', s', u) ->
  cfgR l0 n (enc (phiON P s))
       (tc tE *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat Hs) (DdE *> [S0]^^(u + g) *> r))
    -[tm]->* cfgR l0 (chainInc cs fin + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r).
Proof.
  induction Hs as [|H Hs IH]; intros cs P s G fin P' s' u l0 n g r Hc.
  - destruct cs; [|discriminate]. cbn [chainb] in Hc. cbn [map trainR chainInc fold_right].
    exact (finalb_sound_u P s G fin P' s' u l0 n g r Hc).
  - destruct cs as [|st cs]; [discriminate|]. cbn [chainb] in Hc.
    destruct (stepb P s G H st) as [G'|] eqn:Hst; [|discriminate].
    pose proof (stepb_sound_u P s G H st G' l0 n (trainR (map N.to_nat Hs) (DdE *> [S0]^^(u + g) *> r)) Hst) as H1.
    destruct st as [[[[k1 gc] k2] P2] s2].
    pose proof (IH cs P2 s2 G' fin P' s' u l0 (stepInc (k1, gc, k2, P2, s2) + n) g r Hc) as H2.
    cbn [map trainR]. eapply evstep_trans; [exact H1|].
    rewrite chainInc_cons.
    match goal with |- _ -[tm]->* cfgR _ ?N _ _ => replace N with (chainInc cs fin + (stepInc (k1, gc, k2, P2, s2) + n)) by lia end.
    exact H2.
Qed.
Theorem child_entry_u P (rho k1 : N) gc W s K c Xr kr ur P0 s0 cs fin P' s' uf lb K0 n G2 g r :
  2 <= P -> (k1 <= rho)%N -> (rho <= LpN (S P) - 1)%N -> gc <= 3 ->
  enc (phiEN (S P) (rho - k1)) = Tp :: T1 :: W ->
  lin3s_frame.psweep [3] W = Some (2 :: s :: K) -> forallb (Nat.leb 2) (s :: K) = true ->
  dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, c) ->
  lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp] = Xr ->
  iterC kr Xr tE = Some (enc (phiON P0 s0), tE, ur) -> (N.of_nat ur <= 6 * LpN P)%N ->
  chainb P0 s0 (6 * LpN P - N.of_nat ur) (gapsN (P - 1) ++ [6%N]) cs fin = Some (P', s', uf) ->
  (Kd P + Z.of_nat uf <= Z.of_nat G2 - Uout P)%Z ->
  Z.of_nat g = (Z.of_nat G2 - Uout P - Kd P - Z.of_nat uf)%Z ->
  cfgR (ls lb K0) n (enc (phiEN (S P) rho))
    (tc tE *> [S0]^^(N.to_nat (usedFN (FE (S P) tE) rho k1) + gc) *> D7 (Vpl (S P)) (tc tE *> [S0]^^(c + G2) *> r))
  -[tm]->+ cfgR (ls lb K0) (chainInc cs fin + 3 * kr + 3 + 3 * N.to_nat k1 + n) (enc (phiON P' s')) (tc t1 *> [S0]^^g *> r).
Proof.
  intros HP Hk Hr Hg HY HW HF Hd HX Hi Hu Hc HG Hgz.
  assert (HK : Forall (le 2) (lin3c9_glue.c7toks (keyE gc) s ++ K)).
  { apply lin3d23_casc.forallb_le2 in HF. inversion HF; subst.
    apply Forall_app. split; [|assumption].
    destruct gc as [|[|[|[|gc]]]]; cbn [keyE lin3c9_glue.c7toks]; repeat constructor; lia. }
  pose proof (bc_child P rho k1 gc W s K (ls lb K0) n c ([S0]^^G2 *> r) ltac:(lia) Hk Hr Hg HY HW Hd) as H1.
  rewrite <- zeros_add in H1.
  destruct (child_resume P (ls lb K0) (lin3c9_glue.c7toks (keyE gc) s ++ K) (3 + (3 * N.to_nat k1 + n)) G2 r
              HP HK ltac:(lia)) as (g' & Hg' & H2).
  rewrite <- app_assoc in H2.
  rewrite HX in H2.
  assert (Eg : g' = uf + g) by lia.
  assert (E6 : 6 * Lp P = ur + N.to_nat (6 * LpN P - N.of_nat ur)) by (rewrite LpN_eq in *; lia).
  destruct (iterC_steps kr Xr tE _ tE ur (ls lb K0) (3 + (3 * N.to_nat k1 + n)) (N.to_nat (6 * LpN P - N.of_nat ur))
              (trainR (dgaps (P - 1) ++ [6]) (DdE *> [S0]^^g' *> r)) Hi) as [t3 [_ H3]].
  pose proof (chainb_sound_u _ cs P0 s0 _ fin P' s' uf (ls lb K0) (3 * kr + (3 + (3 * N.to_nat k1 + n))) g r Hc) as H4.
  eapply progress_trans; [exact H1|]. eapply progress_evstep_trans; [exact H2|].
  rewrite E6.
  eapply evstep_trans; [exact (without_counter _ _ _ _ H3)|].
  rewrite dgaps_N, Eg.
  replace (chainInc cs fin + 3 * kr + 3 + 3 * N.to_nat k1 + n) with (chainInc cs fin + (3 * kr + (3 + (3 * N.to_nat k1 + n))))
    by lia.
  exact H4.
Qed.
Definition ChildCertU (Pb rho gbc P1 sf cE : nat) (U : Z) (inc : nat) : Prop :=
  forall lb K0 n G2 g r, (U <= Z.of_nat G2)%Z -> Z.of_nat g = (Z.of_nat G2 - U)%Z ->
    cfgR (ls lb K0) n (enc (phiE Pb rho)) (tc tE *> [S0]^^gbc *> D7 (Vpl Pb) (tc tE *> [S0]^^(cE + G2) *> r))
    -[tm]->+ cfgR (ls lb K0) (inc + n) (enc (phiO P1 sf)) (tc t1 *> [S0]^^g *> r).
End lin3m1_ucert.

Module lin3d26_hand.
Import lin3t_round lin3k_phi lin3d14_kappa lin3d16_seeds lin3d25_comp.
Local Open Scope Z_scope.
Definition wk (n : nat) : nat := 50 + 80 * Lp n.
Lemma six_Lp P : 6 * Z.of_nat (Lp P) = 2 ^ muZ P - 2.
Proof.
  pose proof (Lp_Z P) as L. rewrite pow4_pow2 in L. unfold muZ.
  replace (Z.of_nat (2 * P + 3)) with (2 * Z.of_nat (S P) + 1) by lia.
  rewrite Z.pow_add_r by lia. lia.
Qed.
Lemma Lp_ge4 p : (4 * p + 1 <= Lp (S p))%nat.
Proof. pose proof (lin3d18_late.Lp_ge p). cbn [Lp]. lia. Qed.
Lemma cA_closed n : cA (pk (S n)) = 414 * Z.of_nat (Lp n) + 122.
Proof.
  pose proof (e_pkn (S n)) as E. cbn [Nat.eqb] in E.
  destruct (pk (S n)) as [|p] eqn:Ep; [unfold pk in Ep; lia|].
  destruct (cA_eq_cB p t1 (or_intror eq_refl)) as [_ E2]. unfold cA. rewrite E in E2.
  unfold pk in Ep. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in E2. lia.
Qed.
End lin3d26_hand.
