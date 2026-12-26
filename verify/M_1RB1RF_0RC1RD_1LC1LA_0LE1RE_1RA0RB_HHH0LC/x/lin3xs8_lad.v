From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d26_debris.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife lin3e51_wake lin3e51_wakef lin3e51_vb lin3e90_dig lin3e93_frz lin3e93_sweep lin3s3_fdesc.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e136_frz lin3e98_frz0 lin3w58_life.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require Import lin3w58_desc.
(* lin3xs8_lad (gen_lad.py from lin3w58_desc.v): the descent of the wake with too little room, small register at any level q; i = number of levels finished above it (i = 0 is lin3w58_desc).  No level, no route, no register margin.
   Not a statement that the machine never halts. *)
Section Ladder.
Variables (q P1 e g : nat).
Hypothesis Hq : 2 <= q.
Hypothesis HE : bandE q e.
Fixpoint lwt (i : nat) : list rt := match i with O => repeat Tp (3 * e + 20) | S j => repeat Tp (6 * Lp (q + S j) - 1) ++ T1 :: T0 :: lwt j end.
Definition lend (r : side) : side := fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r).
Fixpoint lbody (i : nat) (r : side) : side := match i with O => [S0]^^(3 * e + 20) *> lend r | S j => [S0]^^(6 * Lp (q + S j)) *> mk6 *> lbody j r end.
Definition lbeh (i : nat) (r : side) : side := mk6 *> lbody i r.
Lemma lbeh_0 r : lbeh 0 r = tbeh q P1 e g r. Proof. reflexivity. Qed.
Lemma rs_lwt i r : rs (lwt i) (lend r) = lbody i r.
Proof.
  induction i as [|i IH]; cbn [lwt lbody].
  - rewrite <- (app_nil_r (repeat Tp (3 * e + 20))), rs_repP. reflexivity.
  - rewrite rs_repP. cbn [rs]. rewrite IH. cbn [rc]. change ([S0; S1; S1; S1] *> [S1; S1; S1] *> ?x) with (S0 >> mk6 *> x). rewrite zeros_S.
    pose proof (Lp_ge (q + S i)). replace (S (6 * Lp (q + S i) - 1)) with (6 * Lp (q + S i)) by lia. reflexivity.
Qed.
Definition E (i : nat) : nat := e + 8 * Lp (q + i) - 8 * Lp q.
Lemma grow_i i : 8 * Lp q + 5 * i <= 8 * Lp (q + i).
Proof. induction i as [|i IH]; [replace (q + 0) with q by lia; lia|]. replace (q + S i) with (S (q + i)) by lia. cbn [Lp]. lia. Qed.
Lemma room_e i : 9 * (q + i) + 13 <= E i + 4 * (q + i) + 9.
Proof.
  destruct HE as (B1 & _). unfold polyL in B1. assert (5 * q + 8 <= mf q) by (unfold mf; nia). pose proof (grow_i i). unfold E. lia.
Qed.
Lemma walk2 m W : walk [2; S (S (S m))] (Tp :: W) = Some (repeat Tp (S m) ++ T1 :: T0 :: W).
Proof. cbn. reflexivity. Qed.
Lemma deep_life i : forall r1, q + i + 1 <= P1 -> r1 + clO (q + i) (2 * Lp (q + i) - 2) = E i + 4 * (q + i) + 9 ->
  forall l K r,
    cfgR (ls l K) 2 (enc (phiO (q + i) (2 * Lp (q + i) - 2))) (tc tE *> [S0]^^r1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    CHr l K (Tp :: lwt i) (lend r).
Proof.
  induction i as [|i IH]; intros r1 HP Hr l K r.
  - rewrite Nat.add_0_r in *. unfold E in Hr. rewrite Nat.add_0_r in Hr.
    pose proof (small_life q P1 e r1 g Hq HP HE ltac:(lia) l K r) as S0'.
    replace (3 * e + 21) with (S (3 * e + 20)) in S0' by lia. exact S0'.
  - set (Q := q + i) in *. replace (q + S i) with (S Q) in * by (unfold Q; lia).
    pose proof (Lp_ge5 (S Q) ltac:(lia)) as HL. pose proof (Lp_ge5 Q ltac:(unfold Q; lia)) as HL1.
    destruct (conjO Q (2 * Lp Q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c1 Hc1].
    replace (2 * Lp Q - 1 - 1) with (2 * Lp Q - 2) in Hc1 by lia.
    assert (Hc1' : roundT (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 1))) tE = Some (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 2)), tE, c1))
      by (replace (S Q - 1) with Q by lia; exact Hc1).
    pose proof (level_cost (S Q) c1 ltac:(unfold Q; lia) Hc1') as LC. replace (S Q - 1) with Q in LC by lia.
    pose proof (clO_le Q (2 * Lp Q - 2)) as BD. pose proof (room_e i) as RE. fold Q in RE.
    assert (EE : E (S i) = E i + 6 * Lp (S Q) + 2).
    { unfold E. replace (q + S i) with (S Q) by (unfold Q; lia). fold Q. pose proof (grow_i i) as G1. fold Q in G1. cbn [Lp]. lia. }
    set (b := usedF (FO (S Q) tE) (2 * Lp (S Q) - 2) (2 * Lp (S Q) - 2) + usedEnd (FO (S Q) tE) + c1) in *.
    assert (Hb : b <= r1) by lia.
    destruct (fstep (S Q) tE (2 * Lp (S Q) - 2) 2 r1 (ls l K) (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) _ _ c1
              (or_introl eq_refl) ltac:(unfold Q; lia) ltac:(lia) Hc1' ltac:(fold b; exact Hb)) as (_ & _ & R1).
    fold b in R1. replace (S Q - 1) with Q in R1 by lia.
    eapply evstep_trans; [exact R1|].
    eapply evstep_trans; [exact (IH (r1 - b) ltac:(lia) ltac:(lia) (ls l K) _ r)|].
    replace (6 + 3 * (2 * Lp (S Q) - 2) + 2) with (S (S (S (6 * Lp (S Q) - 1)))) by lia.
    eapply evstep_trans; [exact (walk_soundr _ _ _ (ls l K) _ (walk2 _ _) (ex_intro _ _ (or_intror eq_refl)))|].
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
Lemma room_i : 9 * Q + 13 <= E i + 4 * Q + 9. Proof. exact (room_e i). Qed.
Lemma life_walkL D l m r : D <> [] ->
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
  pose proof room_i as PB.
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
  eapply evstep_trans; [exact (deep_life i r1 ltac:(exact HP) Hr1 (base l m) _ r)|].
  replace (6 + 3 * (2 * Lp (S Q) - 3) + 2) with (S (S (S (6 * Lp (S Q) - 4)))) by lia.
  assert (HW : walk ([2; S (S (S (6 * Lp (S Q) - 4)))] ++ stk D) (Tp :: lwt i) =
               Some (enc (inc_head D) ++ repeat Tp (6 * Lp (S Q) - 4) ++ T1 :: T0 :: lwt i)).
  { cbn [app walk nz andb Nat.leb repeat]. unfold wstep. cbn [Nat.sub repeat app tl0 nz andb Nat.leb walk].
    rewrite walk_stk by (try exact HD; reflexivity). cbn [tl0 repeat app]. reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_repP. cbn [rs rc].
  cbn [rs]. unfold lbeh. rewrite rs_lwt.
  change ([S0; S1; S1; S1] *> [S1; S1; S1] *> ?x) with (S0 >> mk6 *> x).
  rewrite zeros_S. replace (S (6 * Lp (S Q) - 4)) with (6 * Lp (S Q) - 3) by lia. apply evstep_refl.
Qed.
Lemma wake_touchL D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp (S Q) - 3) *> lbeh i r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (life_walkL (1 :: rev K3) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End Ladder.
