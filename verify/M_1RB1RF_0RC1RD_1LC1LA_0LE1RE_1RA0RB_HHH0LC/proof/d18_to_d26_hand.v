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

End lin3d23_casc.

Module lin3d18_lock.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_seeds lin3d18_frame lin3d18_comp.
Local Open Scope nat_scope.
Lemma Vreg_jump P n s0 s : s <= s0 -> s0 <= 2 * Lp P -> Vreg P (3 * (s0 - s) + n) s = Vreg P n s0.
Proof.
  intros H1 H2. unfold Vreg, UO.
  pose proof (odd_cells P t1 s0 (or_intror eq_refl) H2).
  pose proof (odd_cells P t1 s (or_intror eq_refl) ltac:(lia)). lia.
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
  pose proof (Ul_contact (S p) (enc (phiO (S p) s)) Y g (dig_phiO (S p) s) HQ HC) as HU.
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
Proof. intro. exact (shed_top p t1 (or_intror eq_refl)). Qed.
Theorem shed_len p : 1 <= p ->
  (2 ^ muZ p - delta p - Uout p + Z.of_nat (cellsF (FO (S p) t1) 0) = 12 + Z.of_nat (cellsF (FO p t1) (2 * Lp p - 2)))%Z.
Proof.
  intro Hp. pose proof (Lp_pos p).
  pose proof (odd_balance p t1 (2 * Lp p - 2) (or_intror eq_refl) ltac:(lia)) as B.
  unfold Uout, UO, muZ. lia.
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
Import lin3r_rules lin3r_round lin3c3_marker lin3d25_train lin3d26_debris lin3s3_ret.
Definition fw := lin3w_episodes.fw.
(* Each pair [2; 3+m] returns two triples of ones and a gap of size S m. *)
Lemma returned_train Ms v :
  mk6 *> returned (dstk Ms) v = trainR (map S Ms) (mk6 *> v).
Proof.
  induction Ms as [|m Ms IH]; [reflexivity|].
  cbn [dstk map trainR]. rewrite returned_app, <- IH. reflexivity.
Qed.
Lemma returned_dstk m Ms v :
  returned (dstk (m :: Ms)) v = [S0]^^(S m) *> trainR (map S Ms) (mk6 *> v).
Proof. cbn [dstk]. rewrite returned_app, <- returned_train. reflexivity. Qed.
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
Lemma UO_tail P T : T = tE \/ T = t1 -> UO P T (2 * Lp P - 2) = Uout P.
Proof.
  intros [-> | ->]; [|reflexivity]. unfold Uout, UO, Ul, Q0, cellsF, encF, phiF.
  cbn [fst snd tlen tc length]. unfold lin3t_count.QT. change (lin3t_count.pT tE) with (lin3t_count.pT t1). lia.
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
End lin3d27_death.

Module lin3d31_death.
Import lin3r_rules lin3t_round lin3d27_death.
Definition DdE : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1;S1;S1;S1;S1;S1].
Definition death_casc_E := death_cascade tE DdE (or_introl eq_refl)
  (fun l K r => lin3w_episodes.death_100_e l K 3 r).
End lin3d31_death.

Module lin3d31_child.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3c2_phi lin3c3_marker lin3d25_comp lin3d25_train lin3d26_debris
 lin3d27_death lin3d31_death lin3d26_walk lin3s3_ret.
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
Theorem pass_core F (rho k1 : N) gc W s K l0 n c V Yr R :
  famOK F -> (forall x, snd (phiFN F x) = tE) ->
  (k1 <= rho)%N -> (rho <= maxSN F)%N -> gc <= 3 ->
  enc (fst (phiFN F (rho - k1))) = Tp :: T1 :: W ->
  lin3s_frame.psweep [3] W = Some (2 :: s :: K) ->
  dsweep (T1 :: V) tE = Some (Yr, tE, c) ->
  cfgR l0 n (enc (fst (phiFN F rho)))
    (tc tE *> [S0]^^(N.to_nat (usedFN F rho k1) + gc) *> D7 (T1 :: V) (tc tE *> [S0]^^c *> R))
  -[tm]->+
  cfgR (ls l0 (lin3c9_glue.c7toks (keyE gc) s ++ K ++ [O; 3 + (3 * N.to_nat k1 + n)])) 2 Yr (tc tE *> R).
Proof.
  intros HF HT Hk Hr Hg HY HW Hd.
  destruct (phi_jump_N F rho k1 (usedFN F rho k1 + N.of_nat gc) l0 n
              (D7 (T1 :: V) (tc tE *> [S0]^^c *> R)) HF Hr Hk ltac:(lia)) as [t [_ Hj]].
  rewrite !HT in Hj.
  replace (usedFN F rho k1 + N.of_nat gc - usedFN F rho k1)%N with (N.of_nat gc) in Hj by lia.
  rewrite Nat2N.id, HY in Hj.
  replace (N.to_nat (usedFN F rho k1 + N.of_nat gc))
    with (N.to_nat (usedFN F rho k1) + gc) in Hj by lia.
  eapply evstep_progress_trans; [apply (without_counter _ _ _ _ Hj)|].
  pose proof (lin3c2_coll7 (keyE gc) l0 (3 * N.to_nat k1 + n) W s K _ tE _ tE c R HW Hd) as Hc.
  rewrite keyE_T, keyE_g in Hc by exact Hg. rewrite frozen_ls' in Hc. exact Hc.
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
  intros HP Hk Hr Hg HY HW Hd. rewrite (Vpl_head P HP) in Hd |- *.
  exact (pass_core (FE (S P) tE) rho k1 gc W s K l0 n c _ _ R (or_introl eq_refl) (fun _ => eq_refl) Hk Hr Hg HY HW Hd).
Qed.
Fixpoint dgaps (q : nat) : list nat := match q with O => [] | S j => 6 * Lp (S j) :: dgaps j end.
Lemma Mdeath_cons p n : Mdeath (S p) n = (3 + (3 * (2 * Lp (S p) - 2) + n)) :: Mdeath p 2.
Proof. destruct p; reflexivity. Qed.
Lemma map_S_Mdeath q : map S (Mdeath q 2) = dgaps q.
Proof.
  induction q as [|q IH]; [reflexivity|]. rewrite Mdeath_cons. cbn [map dgaps]. rewrite IH.
  pose proof (Lp_pos (S q)). f_equal. lia.
Qed.
Lemma trainR_app A B r : trainR (A ++ B) r = trainR A (trainR B r).
Proof. induction A as [|H A IH]; [reflexivity|]. cbn [app trainR]. rewrite IH. reflexivity. Qed.
Lemma returned_gap m Ms g v :
  returned (dstk (m :: Ms)) ([S0]^^g *> v) = [S0]^^(S m) *> trainR (map S Ms ++ [g]) v.
Proof. rewrite returned_dstk, trainR_app. reflexivity. Qed.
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
  rewrite CHr_ls. unfold lin3w_wipe.CHr. rewrite app_assoc, ls_app3.
  eapply evstep_trans.
  { apply (walk_return _ _ (rs (repeat Tp 6) _)). apply Forall_app. split; [apply dstk_ge2|exact HK]. }
  unfold cfgR, CHr, lin3d23_casc.wfold. fold (lin3w_episodes.fw Kp [Tp]).
  rewrite fw_side by reflexivity. rewrite returned_app, lin3w_episodes.rs_rep_nil.
  destruct P as [|p]; [lia|]. rewrite Mdeath_cons, returned_gap, map_S_Mdeath.
  replace (S (3 + (3 * (2 * Lp (S p) - 2) + 2))) with (6 * Lp (S p)) by (pose proof (Lp_pos (S p)); lia).
  replace (S p - 1) with p by lia. apply evstep_refl.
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
Proof. exact (six_Lp_power P). Qed.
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
