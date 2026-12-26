From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d26_debris lin3c2_coll lin3d25_train lin3e50_btrain lin3e51_blife lin3e51_wake.
From Coq Require Import List Arith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Lemma c_contact7z : forall l r, l {{B}}> [1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma contact7z l K Y r :
  CBr l K [] ([S1]^^7%nat *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls l (2%nat :: K)) 2%nat) [3%nat] Y r.
Proof.
  eapply evstep_trans; [|apply st_T1r].
  unfold CBr, base. cbn [rs rc ls lpow Str_app app].
  exact (c_contact7z (ls l K) ([S1;S1;S1] *> rs Y r)).
Qed.
Local Open Scope nat_scope.
Theorem Blife0 p Y : 1 <= p -> Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)) ->
  forall l K N g r, N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12 ->
  CBr l K [] ([S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  CHr l (dstk p ++ 2 :: K) [T1] ([S1] *> [S0]^^g *> r).
Proof.
  intros Hp EY l K N g r HN. pose proof (Lp_pos p) as HL.
  destruct (conjO p (2 * Lp p - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le p (2 * Lp p - 2)) as BD. pose proof (Lp_ge p) as HG. unfold clO in BD.
  set (D := N - c).
  assert (EN : N = c + D) by (unfold D; lia).
  eapply evstep_trans; [apply contact7z|].
  rewrite EN, <- Nat.add_assoc, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls l (2 :: K)) 2) Y tE _ tE c ([S0]^^(D + g) *> r) Hc)|].
  eapply evstep_trans; [exact (Bdesc p Hp (ls l (2 :: K)) D g r ltac:(unfold clO, D; lia))|].
  unfold CHr. rewrite ls_app'. apply evstep_refl.
Qed.
Section WK0.
Variable U : list nat.
Hypothesis HU : Forall (fun x => x <= 1) U.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p (2 * Lp p - 1)).
Variables (N g : nat).
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p + 4 * p + 12.
Lemma life_walk0 D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S1]^^7 *> rs (T1 :: Y) ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [0]))) ([S0]^^(6 * Lp p) *> trainR (dts p) (Db *> [S0]^^g *> r)).
Proof.
  intro HD.
  eapply evstep_trans; [exact (Blife0 p Y Hp EY (base l m) (stk D) N g r HN)|].
  assert (HW : walk (dstk p ++ 2 :: stk D) [T1] = Some (enc (inc_head (D ++ [0])) ++ wtl p)).
  { rewrite walk_app, walk_dstk. change (2 :: stk D) with ((0 + 2) :: stk D). rewrite <- stk_snoc.
    rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ [] (or_introl eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_wtl. apply evstep_refl.
Qed.
End WK0.
