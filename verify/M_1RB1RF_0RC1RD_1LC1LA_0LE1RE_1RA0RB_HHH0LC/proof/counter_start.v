(* The start of an early level turns like the row of every visit; extra blanks go into the gap behind. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require counter_visit machine_rules register_cost register_late register_view sweep_round sweep_tape walk_left_end.
From L3 Require Import counter_level counter_pass counter_table register_size.
Import machine_rules sweep_tape register_view counter_word counter_cycle counter_pass counter_seed register_late counter_level counter_level_numbers
 counter_visit.
Local Open Scope Z_scope.
#[local] Set Default Proof Using "All".
Section C0.
Variables (m0 : nat).
Hypothesis Hm : (1 <= m0)%nat.
Local Notation p := (lp m0).
Local Notation a := (aL m0).
Local Notation P4 := (p4 (lp m0)).
Local Notation Q := (p4 (lp m0) * p4 (lp m0)).
Lemma EV0_15 : 15 * visitV m0 0 = 4096 * Q - 480 * (P4 * (76 + 160 * a)) - 76.
Proof using Type. rewrite (visit_price m0 0). change (visitY m0 0) with (startY m0). unfold startY. ring. Qed.
Lemma EV0_bd : 240 * Q <= visitV m0 0 /\ visitV m0 0 - visitV m0 1 = 32 * (P4 * (828 + 1440 * a)).
Proof.
  split.
  - pose proof EV0_15. destruct (base_room m0 Hm). pose proof (P4_L m0).
    pose proof (Q_big m0).
    assert (P4 * (76 + 160 * a) <= P4 * P4) by (apply Z.mul_le_mono_nonneg_l; lia). lia.
  - rewrite (visit_drop m0 0). unfold growth. change (16 ^ Z.of_nat 0) with 1. ring.
Qed.
Variables (TA TB : list N).
Hypothesis St : lvSt m0 TA TB.
Local Notation visK := (visK p TA (startY m0) (landY m0)).
Local Notation Visit j := (Start p (visK j) (visitP m0 j)).
(* THE ROW IN FRONT OF VISIT j turns to it, for the first visit as for every other. If it has e blanks more, they go into the gap. *)
Theorem visit_lands j e X : (j <= kOf m0)%nat -> walk_left_end.Barr0 (retS (visK j) ([S0]^^(Z.to_nat (visitN m0 j) + e) *> X)) -[tm]->*
  row_visit.freshReg (S p) (visitY m0 (S j)) (pile (visK j)) (train_left.train train_left.Long (S p) (N.to_nat (Z.to_N (visitFb m0 j))) ([S0]^^e *> X)).
Proof.
  intros J. destruct (visit_room m0 Hm j J) as (_ & N & F).
  pose proof (lev_pa m0). pose proof (Q_big m0). pose proof (P4_L m0).
  destruct (base_room m0 Hm). pose proof (lp_pos m0) as Hp.
  set (r := (Z.to_nat (visitN m0 j) + e)%nat) in *. assert (Er : Z.of_nat r = visitN m0 j + Z.of_nat e) by (unfold r; lia).
  assert (L1 : LN_ (S p) = 4 * LN_ p + 1) by (unfold LN_; rewrite word_block.LpN_S; lia).
  pose proof (trips p Hp TA TB (startY m0) (landY m0) j St (fun i Hi => kOf_trips m0 i (Nat.lt_le_trans _ _ _ Hi J))) as W.
  pose proof (fun H => pair_turn (S p) p _ _ _ _ _ r Hp W H) as T. cbv zeta in T. change (price _ _) with (visitY m0) in T.
  assert (E : visitY m0 (S j) + Z.of_nat r - landY m0 - 6 * LN_ (S p) - 8 * LN_ p - 4 = visitFb m0 j + Z.of_nat e)
    by (rewrite Er, visitY_S; unfold visitFb, visitN, landY; lia).
  rewrite E in T. rewrite <- train_left.train_zeros. replace (N.to_nat (Z.to_N (visitFb m0 j)) + e)%nat with (N.to_nat (Z.to_N (visitFb m0 j + Z.of_nat e))) by lia.
  refine (T _ ltac:(lia) X). destruct j; cbn [firstRow]; change (price _ _) with (visitY m0); [rewrite visitY_S; unfold landY; change (visitY m0 0) with (startY m0); unfold startY|]; lia.
Qed.
(* Then it takes the first marker and is the next visit, in front of the blanks that the row has left. *)
Lemma row_turns j e X : (j < kOf m0)%nat -> walk_left_end.Barr0 (retS (visK j) ([S0]^^(Z.to_nat (visitN m0 j) + e) *> X)) -[tm]->*
  Visit (S j) (Z.to_N (visitFb m0 j)) ([S0]^^e *> X).
Proof.
  intro J. eapply evstep_trans; [exact (visit_lands j e X ltac:(lia))|]. destruct (visit_crosses m0 Hm (S j) J) as (_ & _ & C & _). unfold visitP, visitY in C.
  exact (visit_takes p (lp_pos m0) TA (startY m0) (landY m0) j _ _ (fun i Hi => kOf_trips m0 i (Nat.lt_le_trans _ _ _ Hi J)) ltac:(lia)).
Qed.
(* A VISIT reads visitU blanks and leaves its row. Behind its overflow, g more stay on the tape. *)
Lemma visit_back j g R : (j <= kOf m0)%nat -> Visit j (visitU m0 j + N.of_nat g) R -[tm]->+
  walk_left_end.Barr0 (retS (visK j) ([S0]^^(Z.to_nat (visitN m0 j) + 0) *> register_cost.WOv (2 * p + 4) *> [S0]^^g *> R)).
Proof.
  intro J. rewrite Nat.add_0_r. pose proof (counter_level_stop.kOf_par m0) as Kp. apply (visit_fresh m0 Hm _ _ _ _ J). apply (visit_pos m0 Hm). destruct (Nat.even m0); lia.
Qed.
Theorem visit_next j g R : (j < kOf m0)%nat -> Visit j (visitU m0 j + N.of_nat g) R -[tm]->+
  Visit (S j) (Z.to_N (visitFb m0 j)) (register_cost.WOv (2 * p + 4) *> [S0]^^g *> R).
Proof. intro J. exact (progress_evstep_trans _ _ _ _ (visit_back j g R ltac:(lia)) (row_turns j 0 _ J)). Qed.
Theorem start_extra Fb R X e : Visit 0%nat Fb R -[tm]->+ sweep_round.CHr (pile TA) [] (repeat Tp (S (Z.to_nat (visitN m0 0) + e))) X ->
  Visit 0%nat Fb R -[tm]->+ Visit 1%nat (Z.to_N (visitFb m0 0)) ([S0]^^e *> X).
Proof.
  intro W. eapply progress_trans; [exact W|]. eapply progress_evstep_trans; [exact (back TA _ X)|].
  exact (row_turns 0 e X ltac:(pose proof (counter_level_stop.kOf_ge2 m0); lia)).
Qed.
End C0.
