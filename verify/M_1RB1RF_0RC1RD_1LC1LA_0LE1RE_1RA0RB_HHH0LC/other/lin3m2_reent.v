From BusyCoq Require BB62 Helper TM.
From L3 Require lin3m1_frame lin3m1_uchild.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3d16_comp lin3d18_frame lin3d18_comp lin3d25_comp lin3d25_train lin3d26_debris lin3d28_climb lin3d44_partial lin3m2_ahalf.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Theorem climb1_width P s0 (e : Z) G0 s2 k :
  (forall l0 n G' r, cfgR l0 n (enc (phiO P s0)) (tc t1 *> [S0]^^G0 *> mk6 *> [S0]^^(4 + G') *> r) -[tm]->+
                     cfgR l0 (k + n) (enc (phiO (S P) s2)) (tc t1 *> [S0]^^G' *> r)) ->
  k + rl (enc (phiO (S P) s2)) = rl (enc (phiO P s0)) + G0 + 10.
Proof.
  intro H.
  pose proof (lin3m1_frame.cfgR_width_p tm [] [] 0 k (enc (phiO P s0)) (enc (phiO (S P) s2))
                (tc t1 ++ [S0]^^G0 ++ mk6 ++ [S0;S0;S0;S0]) (tc t1)) as W.
  rewrite !length_app, lin3m1_frame.lpow_len0, !len_flat in W. cbn [length mk6 lin3m1_frame.Lc] in W.
  enough (R : forall l0 r, cfgR (ls l0 []) 0 (enc (phiO P s0)) ((tc t1 ++ [S0]^^G0 ++ mk6 ++ [S0;S0;S0;S0]) *> r) -[tm]->+
                           cfgR (ls l0 []) k (enc (phiO (S P) s2)) (tc t1 *> r))
    by (specialize (W R); change (@length Sym) with (@length sym) in *; lia).
  intros l0 r. cbn [ls]. rewrite !Str_app_assoc. rewrite <- (Nat.add_0_r k).
  exact (H l0 0 0 r).
Qed.
Definition mReZ (P : nat) (e : Z) (H0 : nat) : Z :=
  (Z.of_nat (rl (enc (phiO P (fresh P)))) + (Uout P + e) + 12 + Z.of_nat (tlen t1) +
   (- 4 * e + beta (FO P t1) - 4) - 3 * cstep P e H0 + Fc (S P))%Z.
Definition mRe (P : nat) (e : Z) (H0 : nat) : nat := Z.to_nat (mReZ P e H0).
Theorem reent_step_x P (e : Z) H0 H1 l0 r : 1 <= P -> (0 <= Uout P + e)%Z ->
  ClimbOK P e [H0] -> TrainOK (S P) (cstep P e H0) [H1] ->
  cfgR l0 2 (enc (phiO P (fresh P))) (tc t1 *> [S0]^^(Z.to_nat (Uout P + e)) *> trainR [H0; H1] r) -[tm]->+
  cfgR (ls l0 [2; 3 + mRe P e H0]) 2 (enc (phiO (S P) (fresh (S P))))
       (tc t1 *> [S0]^^(Z.to_nat (Uout (S P) + stepm (S P) (cstep P e H0) H1)) *> r).
Proof.
  intros HP HU HC HT.
  destruct HC as (Hneg & Hev & HCC & HH & _).
  destruct (lin3m1_uchild.climb_canon_u P (fresh P) e HP ltac:(unfold fresh; lia) ltac:(unfold Uout, fresh in *; lia)
              Hneg Hev HCC) as (G0 & s2 & k & HG0 & Hs2 & HUs & Hrun).
  pose proof (climb1_width P (fresh P) e G0 s2 k Hrun) as Wk.
  destruct HT as (Hc1 & Hev1 & Hh1 & _).
  set (e1 := cstep P e H0) in *.
  set (h := Z.to_nat (stepm (S P) e1 H1 + Uout (S P))).
  assert (Hhz : Z.of_nat h = (stepm (S P) e1 H1 + Uout (S P))%Z) by (unfold h; lia).
  assert (HG1 : Z.of_nat (H0 - 4) = (UO (S P) t1 s2 + e1)%Z) by (unfold e1, cstep; rewrite HUs; lia).
  destruct (comp_exact_even (S P) s2 e1 l0 (k + 2) h r ltac:(lia) Hs2 ltac:(lia) Hc1 Hev1)
    as (G' & H' & m & HG' & HH' & Hrun2 & Hm).
  assert (EG : G' = H0 - 4) by lia. subst G'.
  assert (EH : H' = H1).
  { pose proof (nextm_Hblank (S P) e1 0 h) as E. rewrite <- HH' in E. unfold stepm in Hhz.
    unfold nextm in E, Hhz. lia. }
  subst H'.
  assert (Em : m = mRe P e H0).
  { unfold mRe, mReZ. unfold Vreg in Hm. rewrite cellsFO in Hm. fold e1.
    assert (EG0 : Z.of_nat G0 = (Uout P + e)%Z) by (unfold Uout, fresh in *; lia).
    lia. }
  subst m. rewrite shed_base_ls in Hrun2.
  pose proof (Hrun l0 2 (H0 - 4) (trainR [H1] r)) as R1.
  replace (Z.to_nat (Uout P + e)) with G0 by (unfold Uout, fresh in *; lia).
  cbn [trainR]. replace H0 with (4 + (H0 - 4)) at 1 by lia.
  eapply progress_trans; [exact R1|]. cbn [trainR] in Hrun2.
  replace (Z.to_nat (Uout (S P) + stepm (S P) e1 H1)) with h by (unfold h; f_equal; lia).
  unfold fresh. exact Hrun2.
Qed.
