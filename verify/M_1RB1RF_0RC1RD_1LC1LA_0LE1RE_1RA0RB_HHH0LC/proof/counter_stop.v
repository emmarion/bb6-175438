(* The register that ends an early level: its size, its train, and the row of blanks that it leaves. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require fall_early_value machine_rules register_climb register_late register_marker_climb register_round tape_walk train_left walk_left_end.
From L3 Require Import row_gaps row_visit visit_landing counter_level counter_pass counter_table size_early.
Import child_behind_parent(childToken) size_costs counter_cycle counter_seed counter_level register_late counter_pass_even counter_table counter_level_sizes machine_rules
 register_round tape_walk register_climb register_marker_climb train_left walk_left_end counter_word counter_pass row_visit visit_landing.
Local Open Scope Z_scope.
(* THE STOP. The register that ends a level is a fresh one that falls through a train. Its letters and the markers of the
   train are 2 p + 2 together: p + 1 and p + 1 at an odd level, p + 2 and p at an even one, where one register more has
   run and left two tokens (b = true). All that follows reads only the value, the word and the count of this register.
   The first register has p + 1 letters at both parities. At an even level its price is just too low for the whole train of
   p + 1 markers; it takes one marker, and the two tokens are the entry of this turn in the list. *)
Section Stop.
Variables (b : bool) (m : nat).
Local Notation p := (lp m).
Definition stopM : nat := if b then S (S p) else S p.
Definition stopQ : nat := if b then p else S p.
(* The register of visit k, and at an even level what it becomes in the round that changes the sizes. *)
Definition stopP : Z := let A := visitY m (S (kOf m)) in if b then shiftA (S p) p (landY m) A else A.
(* When the stop overflows, it leaves a row of stopA - 2 blanks. *)
Definition stopA : Z := fall_early_value.exitRow stopQ stopM stopP.
Definition reTokE : N := let A := visitY m (S (kOf m)) in one_marker.mark (S p) (A + shiftY p A).
Definition stepTail (A : list N) : list N := if b then reTokE :: tailO m A else tailO m A.
Lemma stop_width : (stopM + stopQ = 2 * p + 2)%nat.
Proof. unfold stopM, stopQ. destruct b; lia. Qed.
End Stop.
Definition stepTime (b : bool) (m : nat) : Z := childToken (2 * lp m + 4) (stopA b m) (landY m - 2).
Notation levelTail m := (stepTail (Nat.even m) m).
Notation levelTime m := (stepTime (Nat.even m) m).
Section PinchG.
Variables (m : nat) (K : list N) (t : Z).
Local Notation p' := (lp m).
Local Notation Q := (pk (S m)).
Local Notation A := (tokensA m K t).
Hypothesis T6 : 6 <= t.
Hypothesis PA : prefixAt m K t t.
Local Notation start := (4 * startY m + 18 * LN_ p' + 6).
Lemma second_part (Fb : nat) R : Barr0 (retS (Z.to_N (t - 2) :: K) (openTrain Long p' Fb R)) -[tm]->+ Start p' A start (N.of_nat Fb) R.
Proof.
  pose proof (pk_ge (S m)) as HQ. pose proof (lp_pk m) as EQ. pose proof (one_marker.Lp_wide p' ltac:(lia)) as W. unfold Start. rewrite Nat2N.id. replace (S p') with Q by lia.
  assert (L1 : LN_ Q = 4 * LN_ p' + 1) by (replace Q with (S p') at 1 by lia; apply LN_S). pose proof (size_costs.room_bounds Q) as [U _].
  assert (HL : Z.of_nat (6 * Lp p') = 6 * LN_ p') by (unfold LN_; rewrite register_jump.LpN_eq; lia).
  replace start with (160 * aL m + 76 + 6 * LN_ Q - Z.of_nat (6 * Lp p')) by (unfold startY; lia).
  apply (run_short m K t T6 PA (6 * Lp p') (train Long p' Fb R)); unfold aL in *; cbn [pk] in *; lia.
Qed.
(* The turn takes the toll of the train from the price. The g blanks above it lie behind the new register. *)
Theorem pinch_gap (a g G : nat) X : prefixAt m K t (Z.of_nat a + 2) -> priceOf p' (t + readY m - (Z.of_nat a + 2)) = price_register.tollL p' + Z.of_nat g -> Barr0 (retS K ([S0]^^a *> mk6 *> [S0]^^G *> X)) -[tm]->+ Start p' A start (N.of_nat g) (mk6 *> [S0]^^G *> X).
Proof.
  intros PT Er. pose proof (pk_ge (S m)) as HQ. pose proof (lp_pk m) as EQ. destruct (PT G X) as (C & St & R1). rewrite Z.add_simpl_r, Nat2Z.id in R1.
  cbn [row_gaps.trailR] in R1. rewrite Nat2N.id in R1.
  assert (Pay : 0 <= priceOf p' (t + readY m - (Z.of_nat a + 2)) - price_register.tollL p') by lia.
  assert (R2 := toll_walk p' _ _ _ _ _ ltac:(lia) Pay (stands_brings (register_view.pile K) (mk6 *> [S0]^^G *> X) St)). rewrite Er, Z.add_simpl_l, Z_N_nat, Nat2Z.id in R2.
  assert (R3 := walk_back K (Z.to_N t) (6 * register_jump.LpN p' + 2) (6 * Lp p') (train Long p' g (mk6 *> [S0]^^G *> X)) ltac:(lia) ltac:(rewrite register_jump.LpN_eq; lia)).
  replace (Z.to_N t - 2)%N with (Z.to_N (t - 2)) in R3 by lia. eapply progress_trans; [exact R1|]. eapply progress_trans; [exact R2|]. eapply progress_trans; [exact R3|].
  exact (second_part g _).
Qed.
End PinchG.
