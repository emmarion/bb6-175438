From BusyCoq Require BB62 Helper TM.
From L3 Require lin3c1_entry lin3d0_closure lin3e108_end lin3e131_frzv3 lin3e136_d1 lin3e51_blife lin3e51_wakef.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d26_walk lin3d27_death lin3d40_hp lin3m1_shed lin3d44_partial lin3s7_blk lin3e12_place lin3e82_word lin3e136_gap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fbehind1 (p g : nat) (r : side) : side := trainR (dtr p) (mk6 *> [S0]^^6 *> Ddeath *> [S0]^^g *> r).
Lemma Blife1T p l gg : 1 <= p -> l <= 1 -> 2 <= gg <= 3 ->
  forall L K N g r, Forall (le 2) K -> N + rl (Tp :: T1 :: lin3e51_wakef.fzr p) = 8 * Lp p + 4 * p + 12 ->
  CBr L K [] (tc (tailOf l) *> [S0]^^gg *> [S1]^^7 *> rs (T1 :: lin3e51_wakef.fzr p) ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
  L {{C}}> [S1;S0] *> rs (fw ((l + gg + 4) :: K) (repeat Tp (6 * Lp p))) ([S0] *> fbehind1 p g r).
Proof.
  intros Hp Hl Hg L K N g r HK HN. pose proof (Lp_pos p) as HL.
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
  eapply evstep_trans; [apply (lin3e131_frzv3.fcontact l gg L K Y _ Hl Hg)|].
  eapply evstep_trans; [exact (lin3c1_entry.after_gadget (base (ls L ((l + gg + 4) :: K)) 2) Y t1 _ t1 c ([S0]^^(D + g) *> r) Hc)|].
  pose proof (train_free_x p (Kd p + Z.of_nat g) (D + g) L ((l + gg + 4) :: K) [] 2 r Hp
                ltac:(constructor; [lia|exact HK]) ltac:(unfold D; lia) ltac:(lia)) as T.
  change (fresh p) with (2 * Lp p - 2) in T. rewrite app_nil_r in T.
  unfold wlist in T. cbn [app] in T. rewrite (Mdeath_hd p Hp) in T.
  change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T.
  rewrite (rs_rep 6) in T. fold (dtr p) in T.
  replace (S (6 * Lp p - 1)) with (6 * Lp p) in T by lia.
  replace (Z.to_nat (Kd p + Z.of_nat g - Kd p)) with g in T by lia.
  apply progress_evstep. exact T.
Qed.
Lemma stk_ge2 D : Forall (le 2) (stk D).
Proof. unfold stk. apply Forall_rev. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (y & <- & _). lia. Qed.
Lemma fw_token t D M : 6 <= t <= 8 -> D <> [] -> fw (t :: stk D) (repeat Tp (S M)) = enc (inc_head D ++ [t - 2]) ++ repeat Tp M.
Proof.
  intros Ht HD. unfold fw. apply lin3d0_closure.fw_walk.
  assert (C : t = 6 \/ t = 7 \/ t = 8) by lia.
  destruct C as [-> | [-> | ->]]; cbn [walk Nat.leb nz repeat andb]; unfold wstep; cbn [Nat.sub tl0 repeat app];
    (rewrite walk_stk by (try exact HD; reflexivity)); rewrite enc_app, <- app_assoc; reflexivity.
Qed.
Theorem v3_stack1 p N g l gg D L m r : 1 <= p -> N + rl (Tp :: T1 :: lin3e51_wakef.fzr p) = 8 * Lp p + 4 * p + 12 ->
  l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> lin3e51_wakef.fzB p ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
  cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^(6 * Lp p) *> fbehind1 p g r).
Proof.
  intros Hp HN Hl Hg HD. unfold lin3e51_wakef.fzB. pose proof (Lp_pos p) as HL.
  pose proof (Blife1T p l gg Hp Hl Hg (base L m) (stk D) N g r (stk_ge2 D) HN) as R.
  replace (6 * Lp p) with (S (6 * Lp p - 1)) in R by lia.
  rewrite (fw_token (l + gg + 4) D (6 * Lp p - 1) ltac:(lia) HD) in R.
  replace (l + gg + 4 - 2) with (l + gg + 2) in R by lia.
  rewrite rs_app, rs_rep, zeros_r in R.
  replace (S (6 * Lp p - 1)) with (6 * Lp p) in R by lia.
  exact R.
Qed.
