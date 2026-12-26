From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e51_vb lin3e51_blife lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e138_life1 lin3s3_fdesc lin3c1_entry lin3e612_life lin3e612_under.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma child_walk p Y : 2<=p -> Tp::T1::Y=enc (phiO p (2*Lp p-2)) ->
 forall N g, N+rl (Tp::T1::Y)=8*Lp p+4*p+9 ->
 forall D l m r, D<>[] ->
 CBr (base l m) (stk (D++[0])) [] ([S1] *> rs (T1::Y) ([S1] *> [S0]^^(N+g) *> r)) -[tm]->*
 cfgR l m (enc (inc_head D)) ([S0]^^(6*Lp p-3) *> fbehind1 p g r).
Proof.
 intros Hp EY N g HN D l m r HD.
 rewrite stk_snoc. change (0+2) with 2.
 pose proof (Lp_ge5 p ltac:(lia)) as HL. pose proof (Lp_ge5 (p-1) ltac:(lia)) as HL1.
 assert (ELp:Lp p=4*Lp (p-1)+1) by (replace p with (S (p-1)) at 1 by lia;reflexivity).
  destruct (conjO p (2 * Lp p - 2) t1 (or_intror eq_refl) ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp p - 2 - 1) with (2 * Lp p - 3) in Hc0 by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C0. cbn [tlen tc length] in C0. rewrite <- EY in C0, Hc0.
  destruct (conjO (p - 1) (2 * Lp (p - 1) - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c1 Hc1].
  replace (2 * Lp (p - 1) - 1 - 1) with (2 * Lp (p - 1) - 2) in Hc1 by lia.
  pose proof (level_cost_one p (2 * Lp p - 3) c1 Hp ltac:(lia) Hc1) as LC.
  pose proof (clO_le (p - 1) (2 * Lp (p - 1) - 2)) as BD. pose proof (Lp_ge (p - 1)) as HG.
  set (b := usedF (FO p t1) (2 * Lp p - 3) (2 * Lp p - 3) + usedEnd (FO p t1) + c1) in *.
  set (D' := 8 * Lp (p - 1) + 4 * (p - 1) + 9 - clO (p - 1) (2 * Lp (p - 1) - 2)).
  unfold clO in LC, BD.
  assert (EN : N = c0 + (b + D')) by (unfold D', clO; lia).
  eapply evstep_trans; [apply wake1_r|].
  rewrite EN, <- !Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (stk D)) 2) Y t1 _ t1 c0 ([S0]^^(b + (D' + g)) *> r) Hc0)|].
  destruct (fstep p t1 (2 * Lp p - 3) 2 (b + (D' + g)) (ls (base l m) (stk D)) r _ _ c1 (or_intror eq_refl) Hp ltac:(lia) Hc1 ltac:(fold b; lia))
    as (_ & _ & R1).
  fold b in R1.
  eapply evstep_trans; [exact R1|].
  replace (b + (D' + g) - b) with (D' + g) by lia.
  replace (6+3*(2*Lp p-3)+2) with (6*Lp p-1) by lia.
  apply wake_stack;[lia|exact HD|].
  pose proof (enough_child (p-1) ltac:(lia)). unfold clO in H. unfold D'. lia.
Qed.
