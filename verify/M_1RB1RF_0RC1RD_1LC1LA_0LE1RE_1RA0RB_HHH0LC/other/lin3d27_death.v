From BusyCoq Require BB62 Helper TM.
From L3 Require lin3s_shed lin3w_episodes lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d14_kappa lin3d18_frame lin3d18_late lin3d18_lock lin3d25_comp lin3d25_train lin3d26_debris.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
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
