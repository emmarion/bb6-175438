(* lin3xw8_lad (lin3xw8, 2026-12-25): THE KE LADDER RUNG WITH THE INNER RESIDUE A PARAMETER.
   deep_lifeR : lin3xs8_lad.deep_life for odd e (bandR): the small register finishes i levels and refreezes at level q.
   touchLR    : lin3xw2_touch.touchL for odd e: the object `fzB (q+i), too little room, older word` touched once by a register on KE at residue 0.
   wake_touchLR : lin3xs8_lad.wake_touchL for odd e (the K1 rung, small register at level q, word at q + i + 1).
   i = 0 is the collision of lin3xi3_desc (w = p); i >= 1 is the KE ladder rung w = q.  No level, no route, no register margin.
   Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d26_debris.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife lin3e51_wake lin3e51_wakef lin3e51_vb lin3e90_dig lin3e93_frz lin3e93_sweep lin3s3_fdesc.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e136_frz lin3e98_frz0 lin3w58_life.

From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d26_debris lin3c2_coll lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wake lin3e51_wakef lin3e54_wake0 lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3xs8_lad lin3xw2_touch lin3xw8_life.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Section LadderR.
Variables (q P1 e g : nat).
Hypothesis Hq : 2 <= q.
Hypothesis HE : bandR q e.
Local Notation lwt := (lin3xs8_lad.lwt q e).
Local Notation lend := (lin3xs8_lad.lend q P1 e g).
Local Notation E := (lin3xs8_lad.E q e).
Local Notation lbeh := (lin3xs8_lad.lbeh q P1 e g).
Lemma room_eR i : 9 * (q + i) + 13 <= E i + 4 * (q + i) + 9.
Proof.
  destruct HE as (B1 & _). unfold polyL in B1. assert (5 * q + 8 <= mf q) by (unfold mf; nia). pose proof (lin3xs8_lad.grow_i q Hq i). unfold E. lia.
Qed.
Lemma deep_lifeR i : forall r1, q + i + 1 <= P1 -> r1 + clO (q + i) (2 * Lp (q + i) - 2) = E i + 4 * (q + i) + 9 ->
  forall l K r,
    cfgR (ls l K) 2 (enc (phiO (q + i) (2 * Lp (q + i) - 2))) (tc tE *> [S0]^^r1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    CHr l K (Tp :: lwt i) (lend r).
Proof.
  induction i as [|i IH]; intros r1 HP Hr l K r.
  - rewrite Nat.add_0_r in *. unfold E in Hr. rewrite Nat.add_0_r in Hr.
    pose proof (small_lifeR q P1 e r1 g Hq HP HE ltac:(lia) l K r) as S0'.
    replace (3 * e + 21) with (S (3 * e + 20)) in S0' by lia. exact S0'.
  - set (Q := q + i) in *. replace (q + S i) with (S Q) in * by (unfold Q; lia).
    pose proof (Lp_ge5 (S Q) ltac:(lia)) as HL. pose proof (Lp_ge5 Q ltac:(unfold Q; lia)) as HL1.
    destruct (conjO Q (2 * Lp Q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c1 Hc1].
    replace (2 * Lp Q - 1 - 1) with (2 * Lp Q - 2) in Hc1 by lia.
    assert (Hc1' : roundT (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 1))) tE = Some (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 2)), tE, c1))
      by (replace (S Q - 1) with Q by lia; exact Hc1).
    pose proof (level_cost (S Q) c1 ltac:(unfold Q; lia) Hc1') as LC. replace (S Q - 1) with Q in LC by lia.
    pose proof (clO_le Q (2 * Lp Q - 2)) as BD. pose proof (room_eR i) as RE. fold Q in RE.
    assert (EE : E (S i) = E i + 6 * Lp (S Q) + 2).
    { unfold E. replace (q + S i) with (S Q) by (unfold Q; lia). fold Q. pose proof (lin3xs8_lad.grow_i q Hq i) as G1. fold Q in G1. cbn [Lp]. lia. }
    set (b := usedF (FO (S Q) tE) (2 * Lp (S Q) - 2) (2 * Lp (S Q) - 2) + usedEnd (FO (S Q) tE) + c1) in *.
    assert (Hb : b <= r1) by lia.
    destruct (fstep (S Q) tE (2 * Lp (S Q) - 2) 2 r1 (ls l K) (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) _ _ c1
              (or_introl eq_refl) ltac:(unfold Q; lia) ltac:(lia) Hc1' ltac:(fold b; exact Hb)) as (_ & _ & R1).
    fold b in R1. replace (S Q - 1) with Q in R1 by lia.
    eapply evstep_trans; [exact R1|].
    eapply evstep_trans; [exact (IH (r1 - b) ltac:(lia) ltac:(lia) (ls l K) _ r)|].
    replace (6 + 3 * (2 * Lp (S Q) - 2) + 2) with (S (S (S (6 * Lp (S Q) - 1)))) by lia.
    eapply evstep_trans; [exact (walk_soundr _ _ _ (ls l K) _ (lin3xs8_lad.walk2 _ _) (ex_intro _ _ (or_intror eq_refl)))|].
    replace (repeat Tp (S (6 * Lp (S Q) - 1)) ++ T1 :: T0 :: lwt i) with (Tp :: lwt (S i)).
    + unfold CHr. cbn [ls]. apply evstep_refl.
    + cbn [lwt]. replace (q + S i) with (S Q) by (unfold Q; lia). reflexivity.
Qed.
Variable i : nat.
Local Notation Q := (q + i).
Variable Y : list rt.
Hypothesis HP : Q + 1 <= P1.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO (S Q) (2 * Lp (S Q) - 2)).
Variable g1 : nat.
Hypothesis Hg1 : g1 + rl (Tp :: T1 :: Y) = E i + 6 * Lp (S Q) + 4 * Q + 15.
Lemma room_iR : 9 * Q + 13 <= E i + 4 * Q + 9. Proof. exact (room_eR i). Qed.
Lemma life_walkLR D l m r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(6 * Lp (S Q) - 3) *> lbeh i r).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  pose proof (Lp_ge5 (S Q) ltac:(lia)) as HL. pose proof (Lp_ge5 Q ltac:(lia)) as HL1.
  destruct (conjO (S Q) (2 * Lp (S Q) - 2) tE (or_introl eq_refl) ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp (S Q) - 2 - 1) with (2 * Lp (S Q) - 3) in Hc0 by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C0. cbn [tlen tc length] in C0. rewrite <- EY in C0, Hc0.
  destruct (conjO Q (2 * Lp Q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c1 Hc1].
  replace (2 * Lp Q - 1 - 1) with (2 * Lp Q - 2) in Hc1 by lia.
  assert (Hc1' : roundT (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 1))) tE = Some (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 2)), tE, c1))
    by (replace (S Q - 1) with Q by lia; exact Hc1).
  pose proof (level_cost_s (S Q) (2 * Lp (S Q) - 3) c1 ltac:(lia) ltac:(lia) Hc1') as LC.
  replace (S Q - 1) with Q in LC by lia.
  pose proof (clO_le Q (2 * Lp Q - 2)) as BD. pose proof (Lp_ge Q) as HG.
  set (b := usedF (FO (S Q) tE) (2 * Lp (S Q) - 3) (2 * Lp (S Q) - 3) + usedEnd (FO (S Q) tE) + c1) in *.
  pose proof room_iR as PB.
  set (r1 := E i + 4 * Q + 9 - clO Q (2 * Lp Q - 2)).
  assert (Hr1 : r1 + clO Q (2 * Lp Q - 2) = E i + 4 * Q + 9) by (unfold r1; lia).
  unfold clO in LC at 1.
  assert (EN : g1 = c0 + (b + r1)) by lia.
  eapply evstep_trans; [apply wake1_r|].
  rewrite EN, (zeros_add c0 (b + r1)).
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (stk D)) 2) Y tE _ tE c0 _ Hc0)|].
  destruct (fstep (S Q) tE (2 * Lp (S Q) - 3) 2 (b + r1) (ls (base l m) (stk D)) (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) _ _ c1
              (or_introl eq_refl) ltac:(lia) ltac:(lia) Hc1' ltac:(fold b; lia)) as (_ & _ & R1).
  fold b in R1. replace (S Q - 1) with Q in R1 by lia. replace (b + r1 - b) with r1 in R1 by lia.
  eapply evstep_trans; [exact R1|].
  rewrite <- lin3d26_debris.ls_app'.
  eapply evstep_trans; [exact (deep_lifeR i r1 ltac:(exact HP) Hr1 (base l m) _ r)|].
  replace (6 + 3 * (2 * Lp (S Q) - 3) + 2) with (S (S (S (6 * Lp (S Q) - 4)))) by lia.
  assert (HW : walk ([2; S (S (S (6 * Lp (S Q) - 4)))] ++ stk D) (Tp :: lwt i) =
               Some (enc (inc_head D) ++ repeat Tp (6 * Lp (S Q) - 4) ++ T1 :: T0 :: lwt i)).
  { cbn [app walk nz andb Nat.leb repeat]. unfold wstep. cbn [Nat.sub repeat app tl0 nz andb Nat.leb walk].
    rewrite walk_stk by (try exact HD; reflexivity). cbn [tl0 repeat app]. reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_repP. cbn [rs rc].
  cbn [rs]. unfold lin3xs8_lad.lbeh. rewrite (lin3xs8_lad.rs_lwt q P1 e g).
  change ([S0; S1; S1; S1] *> [S1; S1; S1] *> ?x) with (S0 >> mk6 *> x).
  rewrite zeros_S. replace (S (6 * Lp (S Q) - 4)) with (6 * Lp (S Q) - 3) by lia. apply evstep_refl.
  all: exact Hq.
Qed.
Lemma wake_touchLR D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp (S Q) - 3) *> lbeh i r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (life_walkLR (1 :: rev K3) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End LadderR.
Section RungR.
Variables (q P1 e g i : nat) (Y : list rt).
Hypothesis Hq : 2 <= q.
Hypothesis HE : bandR q e.
Hypothesis HP : q + i + 1 <= P1.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO (q + i) (2 * Lp (q + i) - 1)).
Variable g1 : nat.
Hypothesis Hg1 : g1 + rl (Tp :: T1 :: Y) = lin3xs8_lad.E q e i + 4 * (q + i) + 12.
Lemma walk_anyR D W : D <> [] -> walk (2 :: stk D) (Tp :: W) = Some (enc (inc_head (D ++ [0])) ++ W).
Proof.
  intro HD. change (2 :: stk D) with ((0 + 2) :: stk D). rewrite <- stk_snoc.
  rewrite walk_stk by (try reflexivity; intro Hn; apply app_eq_nil in Hn; destruct Hn; discriminate). reflexivity.
Qed.
Lemma life_walkIR D l m r : D <> [] ->
  CBr (base l m) (stk D) [] ([S1]^^7 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->*
  cfgR l m (enc (inc_head (D ++ [0]))) (lbody q P1 e g i r).
Proof.
  intro HD. pose proof (Lp_ge5 (q + i) ltac:(lia)) as HL.
  destruct (conjO (q + i) (2 * Lp (q + i) - 1) tE (or_introl eq_refl) ltac:(lia)) as [c Hc].
  replace (2 * Lp (q + i) - 1 - 1) with (2 * Lp (q + i) - 2) in Hc by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C1. cbn [tlen tc length] in C1. rewrite <- EY in C1, Hc.
  pose proof (clO_le (q + i) (2 * Lp (q + i) - 2)) as BD. unfold clO in BD.
  pose proof (room_eR q e Hq HE i) as PB.
  set (r1 := g1 - c). assert (EN : g1 = c + r1) by (unfold r1; lia).
  eapply evstep_trans; [apply contact7z|].
  rewrite EN, zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (2 :: stk D)) 2) Y tE _ tE c _ Hc)|].
  eapply evstep_trans; [exact (deep_lifeR q P1 e g Hq HE i r1 HP ltac:(unfold clO, r1; lia) (base l m) (2 :: stk D) r)|].
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ (walk_anyR D (lwt q e i) HD) (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app. erewrite rs_lwt by eassumption. apply evstep_refl.
Qed.
Lemma touchLR D K l n r : sweepE [3] (enc D) = End (stkL K) ->
  cfgR l n (enc (2 :: D)) (tc tE *> [S1]^^7 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K ++ [0])) ([S0]^^(lin3xw2_touch.lfst q e i) *> lin3xw2_touch.lnxt q P1 e g i r).
Proof.
  intro HS. rewrite <- lin3xw2_touch.lbody_eq. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|]. rewrite stkL_stk.
  eapply evstep_trans; [apply (life_walkIR (1 :: rev K) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End RungR.
