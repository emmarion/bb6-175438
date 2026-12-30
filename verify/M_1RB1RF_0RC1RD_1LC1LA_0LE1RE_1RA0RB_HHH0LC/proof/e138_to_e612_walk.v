(* 2 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand e12_to_e12_place e15_to_e17_bval e17_to_e54_endl e51_to_e107_sweep e51_to_z07_low r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e138_life1.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d27_death lin3e12_place
 lin3e51_blife lin3e51_wake lin3e51_wakef.
Definition fbehind1 (p g : nat) (r : side) : side := trainR (dtr p) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r).
(* With a one at the right end the level-one descent leaves only the
   usual pair and a different suffix. The higher levels are unchanged. *)
Lemma finish_one l r :
  cfgR l 2 (enc (phiO 1 8)) (tc t1 *> [S0]^^36 *> r) -[tm]->*
  CHr l (levels [] 1) (repeat Tp 7) (Ddeath *> r).
Proof.
  destruct (death_casc_exact 1 (le_n _) l 2 36 r (Z.le_refl 8)) as (g & E & R).
  change (Z.of_nat g = 0%Z) in E. assert (g = 0%nat) by lia. subst g. apply progress_evstep. exact R.
Qed.
Definition desc_one := descent t1 [] (repeat Tp 7) Ddeath (or_intror eq_refl) finish_one.
Lemma result_one p r :
  stack_result (levels [] p) (repeat Tp 7) (Ddeath *> r)
    ([S0]^^(6 * Lp p) *> trainR (dts p) (Ddeath *> r)).
Proof. apply result_levels. repeat split; constructor. Qed.
Lemma behind_one p g r : 1 <= p ->
  fbehind1 p g r = trainR (dts p) (Ddeath *> [S0]^^g *> r).
Proof. intro H. unfold fbehind1. rewrite lin3e17_val.dts_train by exact H. rewrite dts_dtsN. reflexivity. Qed.
Theorem v3_stack1 p N g l gg D L m r : 1 <= p -> N + rl (Tp :: T1 :: lin3e51_wakef.fzr p) = 8 * Lp p + 4 * p + 12 ->
  l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> lin3e51_wakef.fzB p ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
  cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^(6 * Lp p) *> fbehind1 p g r).
Proof.
  intros Hp HN Hl Hg HD. unfold fzB. rewrite behind_one by exact Hp.
  eapply evstep_trans; [apply (lin3e131_frzv3.fcontact l gg (base L m) (stk D) _ _ Hl Hg)|].
  eapply evstep_trans; [exact (wake_fresh p t1 _ (or_intror eq_refl) (fzr_eq p) _ N g r HN)|].
  eapply evstep_trans; [exact (desc_one p Hp _ _ g r (Bgap_eq p))|].
  exact (result_extra _ _ _ _ (base L m) D (l + gg) (result_one p ([S0]^^g *> r)) HD).
Qed.
End lin3e138_life1.

Module lin3e612_walk.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e51_vb lin3e51_blife lin3e51_wake lin3e138_life1.
Lemma child_walk p Y : 2<=p -> Tp::T1::Y=enc (phiO p (2*Lp p-2)) ->
 forall N g, N+rl (Tp::T1::Y)=8*Lp p+4*p+9 ->
 forall D l m r, D<>[] ->
 CBr (base l m) (stk (D++[0])) [] ([S1] *> rs (T1::Y) ([S1] *> [S0]^^(N+g) *> r)) -[tm]->*
 cfgR l m (enc (inc_head D)) ([S0]^^(6*Lp p-3) *> fbehind1 p g r).
Proof.
  intros Hp EY N g HN D l m r HD. rewrite stk_snoc.
  eapply evstep_trans; [exact (wake_lower p t1 Y (base l m) (stk D) N g r (or_intror eq_refl) Hp EY HN)|].
  eapply evstep_trans; [exact (desc_one (p-1) ltac:(lia) _ _ g r (Bgap_eq _))|].
  rewrite behind_one by lia. unfold CHr at 1. rewrite <- lin3d26_debris.ls_app'.
  pose proof (short_pair _ _ _ _ p ltac:(lia) (result_one (p-1) ([S0]^^g *> r))) as R.
  exact (result_digits _ _ _ _ (base l m) D R HD).
Qed.
End lin3e612_walk.
