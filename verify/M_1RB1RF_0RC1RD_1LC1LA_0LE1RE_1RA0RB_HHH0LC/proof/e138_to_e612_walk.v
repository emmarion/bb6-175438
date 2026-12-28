(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e108_to_xv8_fall e12_to_e12_place e136_to_e608_balance e17_to_e54_endl
 e51_to_e107_sweep e51_to_z07_low r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e138_life1.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3d26_walk lin3d27_death lin3d40_hp lin3m1_shed
 lin3d44_partial lin3s7_blk lin3e12_place lin3e82_word lin3e136_gap.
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
End lin3e138_life1.

Module lin3e138_frz1.
Import List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e51_wakef lin3e131_frzv3.
Section Frz1V3.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Theorem frozen1_V_g23_law_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> fzB p ([S1] *> [S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> lin3e138_life1.fbehind1 p g r).
Proof. exact (objV_g23_hd _ _ _ (fun l gg D L m r Hl Hg HD => lin3e138_life1.v3_stack1 p N g l gg D L m r Hp HN Hl Hg HD) gg h X). Qed.
End Frz1V3.
End lin3e138_frz1.

Module lin3e612_life.
Import lin3e51_blife lin3t_round lin3k_phi lin3b1_jump lin3e136_gap lin3e136_d1 lin3e82_word lin3e108_end lin3d27_death lin3c1_entry lin3d25_comp.
Lemma level_cost_one q s c : 2 <= q -> s <= 2 * Lp q ->
  roundT (enc (phiO (q - 1) (2 * Lp (q - 1) - 1))) t1 = Some (enc (phiO (q - 1) (2 * Lp (q - 1) - 2)), t1, c) ->
  usedF (FO q t1) s s + usedEnd (FO q t1) + c + clO q s = 3 * s + 12 + clO (q - 1) (2 * Lp (q - 1) - 2).
Proof.
  intros Hq Hs HR.
  assert (HF : famOK (FO q t1)) by (right; reflexivity).
  pose proof (usedF_eq (FO q t1) s s HF ltac:(cbn [maxS]; lia) (le_n _)) as U.
  rewrite Nat.sub_diag in U. unfold cellsF, encF in U. cbn [phiF fst snd tlen tc length] in U.
  pose proof (roundT_cells _ _ _ _ _ (shedO q t1)) as C2. cbn [tlen tc length] in C2.
  assert (UE : usedEnd (FO q t1) = 0).
  { unfold usedEnd, cdiff. cbn [phiF endF fst snd tlen tc length]. lia. }
  pose proof (roundT_cells _ _ _ _ _ HR) as C1. cbn [tlen tc length] in C1.
  destruct (shed_out_split (q - 1)) as (Y & HY1 & HY2). replace (S (q - 1)) with q in HY1 by lia.
  rewrite HY1 in C2. rewrite <- HY2 in C1. cbn [rl rtl] in C1, C2.
  unfold clO. rewrite UE. lia.
Qed.
Lemma enough_child p : 1<=p ->
 (Uout p + Kd p + Z.of_nat (clO p (2*Lp p-2))=8*Z.of_nat (Lp p)+4*Z.of_nat p+9)%Z.
Proof.
 intro P. destruct (W0_facts p P) as (_ & L & _ & E & _).
 pose proof (lin3e136_d1.UKg_W0 p P) as U. unfold UKg in U.
 assert (C:regP [0] (W0 p)=enc (phiO p (2*Lp p-2))) by (rewrite E;reflexivity).
 unfold clO. rewrite <-C, (rl_regP [0] (W0 p) eq_refl), L. cbn [hc]. lia.
Qed.
End lin3e612_life.

Module lin3e612_under.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e138_life1 lin3m1_shed lin3e12_place lin3d27_death lin3d26_debris lin3d25_comp lin3d40_hp
 lin3d26_walk.
Lemma wake_stack p D l m G g r : 2<=p -> D<>[] ->
 Z.of_nat G=(Uout (p-1)+Kd (p-1)+Z.of_nat g)%Z ->
 cfgR (ls (ls (base l m) (stk D)) [2;6*Lp p-1]) 2
  (enc (phiO (p-1) (2*Lp (p-1)-2))) (tc t1 *> [S0]^^G *> r) -[tm]->*
 cfgR l m (enc (inc_head D)) ([S0]^^(6*Lp p-3) *> fbehind1 p g r).
Proof.
 intros Hp N E. pose proof (Lp_pos p) as L.
 pose proof (death_walk (p-1) (base l m) (stk D) [] [6*Lp p-4] 2 G r
    ltac:(lia) (stk_ge2 D) ltac:(lia)) as T.
 rewrite app_nil_r in T. change (lin3d26_debris.dstk [6*Lp p-4]) with [2;3+(6*Lp p-4)] in T.
 replace (3+(6*Lp p-4)) with (6*Lp p-1) in T by lia.
 replace (Z.to_nat (Z.of_nat G-Uout (p-1)-Kd (p-1))) with g in T by lia.
 unfold wlist in T. cbn [app List.hd List.tl] in T.
 change (tl0 (repeat Tp 7)) with (repeat Tp 6) in T. rewrite rs_rep in T.
 assert (M:List.map S (Mdeath (p-1) 2)=dtr p).
 { unfold dtr. destruct p as [|[|p]];try lia.
   replace (S (S p)-1) with (S p) by lia. reflexivity. }
 rewrite M in T. unfold fw in T.
 rewrite (lin3d0_closure.fw_walk _ _ _ (walk_stk D (repeat Tp (S (6*Lp p-4))) N eq_refl)) in T.
 rewrite rs_app in T. change (tl0 (repeat Tp (S (6*Lp p-4)))) with (repeat Tp (6*Lp p-4)) in T.
 rewrite rs_rep,zeros_r in T. replace (S (6*Lp p-4)) with (6*Lp p-3) in T by lia.
 apply progress_evstep. exact T.
Qed.
End lin3e612_under.

Module lin3e612_walk.
Import lin3r_rules lin3e51_vb lin3e51_blife lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e138_life1 lin3s3_fdesc lin3c1_entry lin3e612_life
 lin3e612_under.
Lemma child_walk p Y : 2<=p -> Tp::T1::Y=enc (phiO p (2*Lp p-2)) ->
 forall N g, N+rl (Tp::T1::Y)=8*Lp p+4*p+9 ->
 forall D l m r, D<>[] ->
 CBr (base l m) (stk (D++[0])) [] ([S1] *> rs (T1::Y) ([S1] *> [S0]^^(N+g) *> r)) -[tm]->*
 cfgR l m (enc (inc_head D)) ([S0]^^(6*Lp p-3) *> fbehind1 p g r).
Proof.
 intros Hp EY N g HN D l m r HD.
 rewrite stk_snoc. change (0+2) with 2.
 pose proof (Lp_ge5 p ltac:(lia)) as HL.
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
End lin3e612_walk.
