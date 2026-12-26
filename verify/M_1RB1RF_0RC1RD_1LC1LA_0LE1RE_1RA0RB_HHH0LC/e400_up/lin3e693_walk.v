From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d0_closure.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e51_blife lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e138_life1 lin3m1_shed lin3e12_place lin3e136_d1 lin3e82_word lin3e108_end lin3s7_blk lin3d27_death lin3c1_entry lin3e51_wakef lin3d40_hp lin3d26_walk.
Import ListNotations.
From L3 Require Import lin3d44_partial lin3e54_wake0 lin3e136_gap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma wake_last p N g b D0 l m r :
 1<=p -> N+rl (Tp::T1::fzr p)=8*Lp p+4*p+12 -> b<=1 -> D0<>[] ->
 CBr (base l m) (stk D0) [] ([S0]^^b *> fzB p ([S1] *> [S0]^^(N+g) *> r)) -[tm]->*
 cfgR l m (enc (inc_head (D0++[b]))) ([S0]^^(6*Lp p) *> fbehind1 p g r).
Proof.
 intros Hp HN Hb HD. set (L:=base l m).
 assert (A:forall t,CBr L (stk D0) [] ([S0]^^b *> fzB p t) -[tm]->*
    CBr (base (ls L (stk (D0++[b]))) 2) [3] (fzr p) t).
 { intro t. rewrite stk_snoc. destruct b as [|[|b]];[apply contact7z|apply contact7|lia]. }
  pose proof (Lp_pos p) as HL.
  pose proof (lin3e51_wakef.fzr_eq p) as EY. set (Y := lin3e51_wakef.fzr p) in *.
  destruct (conjO p (2 * Lp p - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. rewrite <- EY in C1, Hc.
  destruct (W0_facts p Hp) as (_ & HL0 & _ & EP0 & _).
  assert (Ecl : rl (enc (phiO p (2 * Lp p - 2))) = 6 * p + N.to_nat (cellsW (W0 p)) + 11).
  { assert (EP0' : regP [0] (W0 p) = enc (phiO p (2 * Lp p - 2))) by (rewrite EP0; reflexivity).
    rewrite <- EP0', (rl_regP [0] (W0 p) eq_refl), HL0. cbn [hc]. lia. }
  pose proof (lin3e136_d1.UKg_W0 p Hp) as EU. unfold lin3e108_end.UKg in EU.
  pose proof (lin3e136_gap.cw0_le p Hp) as HC. pose proof (lin3e51_blife.Lp_ge p) as HLp.
  set (D := N - c).
  assert (EN : N = c + D) by (unfold D; lia).
  replace (N + g) with (c + (D + g)) by lia. rewrite (zeros_add c (D + g)).
  eapply evstep_trans; [exact (A _)|].
  eapply evstep_trans; [exact (lin3c1_entry.after_gadget (base (ls L (stk (D0 ++ [b]))) 2) Y t1 _ t1 c ([S0]^^(D + g) *> r) Hc)|].
  pose proof (train_free_x p (Kd p + Z.of_nat g) (D + g) L (stk (D0 ++ [b])) [] 2 r Hp
                (stk_ge2 _) ltac:(unfold D; lia) ltac:(lia)) as T.
  change (fresh p) with (2 * Lp p - 2) in T. rewrite app_nil_r in T.
  unfold wlist in T. cbn [app] in T. rewrite (Mdeath_hd p Hp) in T.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T.
  rewrite (rs_rep 6) in T. fold (dtr p) in T.
  replace (Z.to_nat (Kd p + Z.of_nat g - Kd p)) with g in T by lia.
  unfold fw in T.
  rewrite (lin3d0_closure.fw_walk _ _ _
     (walk_stk (D0++[b]) (repeat Tp (S (6*Lp p-1)))
      ltac:(intro E;apply app_eq_nil in E;tauto) eq_refl)) in T.
  rewrite rs_app in T.
  change (tl0 (repeat Tp (S (6*Lp p-1)))) with (repeat Tp (6*Lp p-1)) in T.
  rewrite rs_rep,zeros_r in T.
  replace (S (6*Lp p-1)) with (6*Lp p) in T by lia.
  apply progress_evstep. exact T.
Qed.
