(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb s_collision_to_shed.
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
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d18_frame lin3d18_late lin3d18_lock lin3d25_comp
 lin3d25_train lin3d26_debris.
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
Lemma life_out q l0 n g r : 1 <= q ->
  exists u, Z.of_nat u = Uout q /\
  cfgR l0 n (enc (phiO q (2 * Lp q - 2))) (tc t1 *> [S0]^^(u + g) *> r) -[tm]->*
  cfgR l0 (3 * (2 * Lp q - 2) + n) (enc (phiO q 0)) (tc t1 *> [S0]^^g *> r).
Proof.
  intro Hq. pose proof (Lp_pos q). assert (HF : famOK (FO q t1)) by (right; reflexivity).
  exists (usedF (FO q t1) (2 * Lp q - 2) (2 * Lp q - 2)). split.
  - rewrite usedF_UO by lia. replace (2 * Lp q - 2 - (2 * Lp q - 2)) with 0 by lia. rewrite UO_zero.
    unfold Uout. lia.
  - destruct (phi_jump (FO q t1) (2 * Lp q - 2) (2 * Lp q - 2) g l0 n r HF ltac:(cbn [maxS]; lia) (le_n _))
      as [t [_ Ht]].
    replace (2 * Lp q - 2 - (2 * Lp q - 2)) with 0 in Ht by lia. cbn [phiF fst snd] in Ht.
    exact (without_counter _ _ _ _ Ht).
Qed.
Lemma death_bottom l0 n G r : (Kd 1 <= Z.of_nat G - Uout 1)%Z ->
  exists g', Z.of_nat g' = (Z.of_nat G - Uout 1 - Kd 1)%Z /\
    cfgR l0 n (enc (phiO 1 (2 * Lp 1 - 2))) (tc t1 *> [S0]^^G *> r) -[tm]->+
    lin3w_wipe.CHr l0 (dstk (Mdeath 1 n)) (repeat Tp 7) (Ddeath *> [S0]^^g' *> r).
Proof.
  intro HG. cbn [Kd] in HG.
  destruct (life_out 1 l0 n (G - (Z.to_nat (Uout 1))) r ltac:(lia)) as (u & Hu & Hlife).
  assert (EG : u + (G - Z.to_nat (Uout 1)) = G) by lia. rewrite EG in Hlife.
  set (g := G - Z.to_nat (Uout 1)) in *.
  assert (Hg : 8 <= g) by lia.
  destruct (Nat.le_exists_sub 8 g Hg) as (g' & Eg & _). rewrite Eg in Hlife. clearbody g. subst g.
  destruct (shed_out_split 0) as (Y & HY1 & HY2).
  assert (Hc : roundT (Tp :: T1 :: Y) t1 = Some (enc (phiO 0 0), t1, 4)).
  { rewrite HY2. vm_compute. reflexivity. }
  set (m := 3 * (2 * Lp 1 - 2) + n) in *.
  exists g'. split; [cbn [Kd]; lia|].
  eapply evstep_progress_trans; [exact Hlife|].
  replace (g' + 8) with (4 + (4 + g')) by lia. rewrite !zeros_add.
  eapply progress_trans; [apply (shedO_machine 1 t1 l0 m)|].
  rewrite HY1. eapply progress_trans; [exact (shedT_sound l0 (3 + m) Y _ t1 t1 4 _ Hc)|].
  eapply progress_trans.
  - exact (roundT_sound _ _ _ _ _ (lin3s_shed.shed_base l0 (3 + m)) 2 _ (round_22 [0] t1)).
  - rewrite lin3d26_debris.shed_base_ls.
    exact (lin3w_episodes.death_100_1 l0 [2; 3 + (3 + m)] 3 ([S0]^^g' *> r)).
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
Theorem death_casc_exact q : 1 <= q -> forall l0 n G r, (Kd q <= Z.of_nat G - Uout q)%Z ->
  exists g', Z.of_nat g' = (Z.of_nat G - Uout q - Kd q)%Z /\
    cfgR l0 n (enc (phiO q (2 * Lp q - 2))) (tc t1 *> [S0]^^G *> r) -[tm]->+
    lin3w_wipe.CHr l0 (dstk (Mdeath q n)) (repeat Tp 7) (Ddeath *> [S0]^^g' *> r).
Proof.
  induction q as [|q IH]; intro Hq; [lia|].
  destruct q as [|p]; [exact death_bottom|].
  intros l0 n G r HG. change (Kd (S (S p))) with (Kturn (S p) + Kd (S p))%Z in HG.
  pose proof (Kd_nonneg (S p)) as HK0.
  assert (HKt : (0 <= Uout (S p) <= Kturn (S p))%Z).
  { pose proof (lin3d26_debris.Ul_top (S p) ltac:(lia)) as U.
    destruct (UO_step (S p) t1 (2 * Lp (S p) - 1) (or_intror eq_refl) ltac:(pose proof (Lp_pos (S p)); lia))
      as (c & E & _ & _).
    replace (2 * Lp (S p) - 1 - 1) with (2 * Lp (S p) - 2) in E by lia.
    pose proof (UO_nonneg (S p) t1 (2 * Lp (S p) - 2) (or_intror eq_refl) ltac:(lia)).
    unfold Uout, Kturn. lia. }
  destruct (shed_margin (S p) t1 0 l0 (3 * (2 * Lp (S (S p)) - 2) + n) r (or_intror eq_refl) ltac:(lia))
    as (c & _ & Hc0).
  set (G2 := G - Z.to_nat (Uout (S (S p))) - c).
  destruct (shed_margin (S p) t1 G2 l0 (3 * (2 * Lp (S (S p)) - 2) + n) r (or_intror eq_refl) ltac:(lia))
    as (c' & Hsh & Hc).
  assert (Ecc : c' = c) by (unfold UO in *; lia). subst c'.
  assert (HcK : (Z.of_nat c = Kturn (S p) - Uout (S p))%Z)
    by (unfold Uout, UO, Kturn, muZ in *; lia).
  assert (HUo : (0 <= Uout (S (S p)))%Z) by (apply UO_nonneg; [right; reflexivity | lia]).
  destruct (life_out (S (S p)) l0 n (c + G2) r ltac:(lia)) as (u & Hu & Hlife).
  assert (EG : u + (c + G2) = G) by (unfold G2; lia). rewrite EG in Hlife.
  destruct (IH ltac:(lia) (lin3s_shed.shed_base l0 (3 + (3 * (2 * Lp (S (S p)) - 2) + n))) 2 G2 r
              ltac:(unfold G2; lia)) as (g' & Hg' & Hrun).
  rewrite lin3d26_debris.shed_base_ls, CHr_ls in Hrun.
  exists g'. split; [change (Kd (S (S p))) with (Kturn (S p) + Kd (S p))%Z; unfold G2 in Hg'; lia|].
  change (Mdeath (S (S p)) n) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + n)) :: Mdeath (S p) 2).
  cbn [dstk].
  eapply evstep_progress_trans; [exact Hlife|].
  eapply progress_trans; [exact Hsh | exact Hrun].
Qed.
Lemma Mdeath_le2 q n : Forall (le 2) (dstk (Mdeath q n)).
Proof.
  revert n. induction q as [|q IH]; intro n; [constructor|]. destruct q as [|p].
  - cbn [Mdeath dstk app]. constructor; [lia | constructor; [lia | constructor]].
  - change (Mdeath (S (S p)) n) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + n)) :: Mdeath (S p) 2).
    cbn [dstk]. apply Forall_app. split; [apply IH | constructor; [lia | constructor; [lia | constructor]]].
Qed.
End lin3d27_death.

Module lin3c6_regok.
Import lin3r_round lin3t_round lin3k_phi.
Local Open Scope nat_scope.
Lemma round_22 R T : roundT (enc (2 :: 2 :: R)) T = Some (T1 :: T0 :: enc R, T, 0).
Proof. reflexivity. Qed.
End lin3c6_regok.

Module lin3d31_death.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d18_frame lin3d18_lock lin3d25_comp lin3d25_train
 lin3d26_debris lin3d27_death.
Local Open Scope nat_scope.
Lemma usedF_T P s k : usedF (FO P tE) s k = usedF (FO P t1) s k.
Proof. unfold usedF, cellsF, encF. cbn [phiF fst snd tlen]. lia. Qed.
Lemma UO_T P s : s <= 2 * Lp P -> UO P tE s = UO P t1 s.
Proof.
  intro Hs. unfold UO.
  pose proof (Ul_phi (FO P tE) s ltac:(left; reflexivity) ltac:(cbn [maxS]; lia)) as H1.
  pose proof (Ul_phi (FO P t1) s ltac:(right; reflexivity) ltac:(cbn [maxS]; lia)) as H2.
  unfold encF, phiF in H1, H2. cbn [fst snd] in H1, H2. rewrite H1, H2, usedF_T. reflexivity.
Qed.
Definition DdE : list Sym := [S1;S1;S1;S1;S1;S1;S0;S1;S1;S1;S1;S1;S1;S1].
Lemma life_out_E q l0 n g r : 1 <= q ->
  exists u, Z.of_nat u = Uout q /\
  cfgR l0 n (enc (phiO q (2 * Lp q - 2))) (tc tE *> [S0]^^(u + g) *> r) -[tm]->*
  cfgR l0 (3 * (2 * Lp q - 2) + n) (enc (phiO q 0)) (tc tE *> [S0]^^g *> r).
Proof.
  intro Hq. pose proof (Lp_pos q). assert (HF : famOK (FO q tE)) by (left; reflexivity).
  exists (usedF (FO q tE) (2 * Lp q - 2) (2 * Lp q - 2)). split.
  - rewrite usedF_T, usedF_UO by lia. replace (2 * Lp q - 2 - (2 * Lp q - 2)) with 0 by lia. rewrite UO_zero.
    unfold Uout. lia.
  - destruct (phi_jump (FO q tE) (2 * Lp q - 2) (2 * Lp q - 2) g l0 n r HF ltac:(cbn [maxS]; lia) (le_n _))
      as [t [_ Ht]].
    replace (2 * Lp q - 2 - (2 * Lp q - 2)) with 0 in Ht by lia. cbn [phiF fst snd] in Ht.
    exact (without_counter _ _ _ _ Ht).
Qed.
Lemma death_bottom_E l0 n G r : (Kd 1 <= Z.of_nat G - Uout 1)%Z ->
  exists g', Z.of_nat g' = (Z.of_nat G - Uout 1 - Kd 1)%Z /\
    cfgR l0 n (enc (phiO 1 (2 * Lp 1 - 2))) (tc tE *> [S0]^^G *> r) -[tm]->+
    lin3w_wipe.CHr l0 (dstk (Mdeath 1 n)) (repeat Tp 7) (DdE *> [S0]^^g' *> r).
Proof.
  intro HG. cbn [Kd] in HG.
  destruct (life_out_E 1 l0 n (G - (Z.to_nat (Uout 1))) r ltac:(lia)) as (u & Hu & Hlife).
  assert (EG : u + (G - Z.to_nat (Uout 1)) = G) by lia. rewrite EG in Hlife.
  set (g := G - Z.to_nat (Uout 1)) in *.
  assert (Hg : 8 <= g) by lia.
  destruct (Nat.le_exists_sub 8 g Hg) as (g' & Eg & _). rewrite Eg in Hlife. clearbody g. subst g.
  destruct (shed_out_split 0) as (Y & HY1 & HY2).
  assert (Hc : roundT (Tp :: T1 :: Y) tE = Some (enc (phiO 0 0), tE, 4)).
  { rewrite HY2. vm_compute. reflexivity. }
  set (m := 3 * (2 * Lp 1 - 2) + n) in *.
  exists g'. split; [cbn [Kd]; lia|].
  eapply evstep_progress_trans; [exact Hlife|].
  replace (g' + 8) with (4 + (4 + g')) by lia. rewrite !zeros_add.
  eapply progress_trans; [apply (shedO_machine 1 tE l0 m)|].
  rewrite HY1. eapply progress_trans; [exact (shedT_sound l0 (3 + m) Y _ tE tE 4 _ Hc)|].
  eapply progress_trans.
  - exact (roundT_sound _ _ _ _ _ (lin3s_shed.shed_base l0 (3 + m)) 2 _ (lin3c6_regok.round_22 [0] tE)).
  - rewrite lin3d26_debris.shed_base_ls.
    exact (lin3w_episodes.death_100_e l0 [2; 3 + (3 + m)] 3 ([S0]^^g' *> r)).
Qed.
Theorem death_casc_E q : 1 <= q -> forall l0 n G r, (Kd q <= Z.of_nat G - Uout q)%Z ->
  exists g', Z.of_nat g' = (Z.of_nat G - Uout q - Kd q)%Z /\
    cfgR l0 n (enc (phiO q (2 * Lp q - 2))) (tc tE *> [S0]^^G *> r) -[tm]->+
    lin3w_wipe.CHr l0 (dstk (Mdeath q n)) (repeat Tp 7) (DdE *> [S0]^^g' *> r).
Proof.
  induction q as [|q IH]; intro Hq; [lia|].
  destruct q as [|p]; [exact death_bottom_E|].
  intros l0 n G r HG. change (Kd (S (S p))) with (Kturn (S p) + Kd (S p))%Z in HG.
  pose proof (Kd_nonneg (S p)) as HK0.
  assert (HKt : (0 <= Uout (S p) <= Kturn (S p))%Z).
  { pose proof (lin3d26_debris.Ul_top (S p) ltac:(lia)) as U.
    destruct (UO_step (S p) t1 (2 * Lp (S p) - 1) (or_intror eq_refl) ltac:(pose proof (Lp_pos (S p)); lia))
      as (c & E & _ & _).
    replace (2 * Lp (S p) - 1 - 1) with (2 * Lp (S p) - 2) in E by lia.
    pose proof (UO_nonneg (S p) t1 (2 * Lp (S p) - 2) (or_intror eq_refl) ltac:(lia)).
    unfold Uout, Kturn. lia. }
  assert (HUT : UO (S p) tE (2 * Lp (S p) - 2) = Uout (S p)) by (unfold Uout; apply UO_T; lia).
  destruct (shed_margin (S p) tE 0 l0 (3 * (2 * Lp (S (S p)) - 2) + n) r (or_introl eq_refl) ltac:(lia))
    as (c & _ & Hc0).
  set (G2 := G - Z.to_nat (Uout (S (S p))) - c).
  destruct (shed_margin (S p) tE G2 l0 (3 * (2 * Lp (S (S p)) - 2) + n) r (or_introl eq_refl) ltac:(lia))
    as (c' & Hsh & Hc).
  fold (UO (S p) tE (2 * Lp (S p) - 2)) in Hc0, Hc. rewrite HUT in Hc0, Hc.
  assert (Ecc : c' = c) by lia. subst c'.
  assert (HcK : (Z.of_nat c = Kturn (S p) - Uout (S p))%Z)
    by (unfold Kturn, muZ in *; lia).
  assert (HUo : (0 <= Uout (S (S p)))%Z) by (apply UO_nonneg; [right; reflexivity | lia]).
  destruct (life_out_E (S (S p)) l0 n (c + G2) r ltac:(lia)) as (u & Hu & Hlife).
  assert (EG : u + (c + G2) = G) by (unfold G2; lia). rewrite EG in Hlife.
  destruct (IH ltac:(lia) (lin3s_shed.shed_base l0 (3 + (3 * (2 * Lp (S (S p)) - 2) + n))) 2 G2 r
              ltac:(unfold G2; lia)) as (g' & Hg' & Hrun).
  rewrite lin3d26_debris.shed_base_ls, CHr_ls in Hrun.
  exists g'. split; [change (Kd (S (S p))) with (Kturn (S p) + Kd (S p))%Z; unfold G2 in Hg'; lia|].
  change (Mdeath (S (S p)) n) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + n)) :: Mdeath (S p) 2).
  cbn [dstk].
  eapply evstep_progress_trans; [exact Hlife|].
  eapply progress_trans; [exact Hsh | exact Hrun].
Qed.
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

Module lin3d26_orbit.
Import lin3d26_walk.
Local Open Scope nat_scope.
Lemma startsPO'_fw K W : Forall (le 2) K -> lin3w_wipe.startsPO' W = true -> lin3w_wipe.startsPO' (fw K W) = true.
Proof.
  revert W. induction K as [|t K IH]; intros W HK HW; [exact HW|].
  inversion HK; subst. rewrite fw_cons. apply IH; [assumption|]. apply lin3w_wipe.startsPO'_wstep. assumption.
Qed.
End lin3d26_orbit.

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
