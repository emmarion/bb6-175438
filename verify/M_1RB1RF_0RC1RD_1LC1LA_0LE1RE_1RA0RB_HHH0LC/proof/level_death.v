(* An early level from its first row to its death, and the price of a level. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require row_visit counter_last_visit.
From L3 Require Import counter_level counter_levels counter_pass register_size.

Import child_behind_parent counter_levels machine_rules tape_walk walk_left_end counter_word register_late counter_level counter_stop register_climb
 train_left counter_level_numbers size_level counter_visit counter_start counter_last_visit sweep_tape sweep_round row_visit.
Local Open Scope Z_scope.
Definition pinchK (n : nat) : list N := levelTail (S n) (seqA n).
(* THE LAST TURN of a level. The row in front of its tail pays the child and the turn: it is the row whose price, as
   the table gives it, is just the toll. The register that turns there dies on its own train for the toll. *)
Definition turnPrice (n : nat) : Z := let p := lp (S (S n)) in
  levelTime (S n) + readY (S (S n)) - 2 + price_register.tollL p - priceOf p 0.
Lemma turn_val n : let L := LN_ (lp (S (S n))) in
  turnPrice n = levelTime (S n) + 8 * L - 3 * Z.of_nat (lp (S (S n))) + 178 * aL (S (S n)) + 53.
Proof.
  intro L. unfold turnPrice, priceOf, readY, price_register.tollL. cbv zeta. pose proof (lp_pos (S (S n))) as Hp.
  set (p := lp (S (S n))) in *. destruct (width_sums (S (S n))) as [_ K3]. destruct (widths (S (S n))) as (T & K & _). rewrite <- lp_pk in T. fold p in K3, T, K.
  pose proof (lev_pa (S (S n))) as Pa. fold p in Pa.
  rewrite K. unfold L, LN_ in *. lia.
Qed.
(* The turn costs more than the time, so the row that it reads is long enough for the table. *)
Lemma turn_low n : levelTime (S n) <= turnPrice n.
Proof.
  rewrite turn_val. cbv zeta. pose proof (lev_Lp (S (S n))). unfold aL. lia.
Qed.
(* All blanks above the price stand in front of the start of the next level. *)
Theorem pinch_seq n (a g : N) (G : nat) X : Z.of_N a = turnPrice n + Z.of_N g -> Barr0 (retS (pinchK n) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  counter_cycle.Start (lp (S (S n))) (seqA (S n))
    (counter_visit.visitP (S (S n)) 0) g (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha. set (p := lp (S (S n))) in *. set (m := S (S n)) in *.
  pose proof (level_long (S n) ltac:(lia) _ _ (seq_runs n)) as Run. fold m in Run.
  pose proof (proj1 (level_time (S n) ltac:(lia))) as Lo. pose proof (Z.square_nonneg (FF (2 * lp (S n) + 4))) as Sq.
  pose proof (turn_low n) as Low. unfold turnPrice in Ha, Low. fold m p in Ha, Low. cbv zeta in Ha, Low. set (tn := levelTime (S n)) in *.
  pose proof (pinch_gap m _ tn ltac:(lia) (Run tn ltac:(lia)) (N.to_nat a) (N.to_nat g) G X (Run (Z.of_nat (N.to_nat a) + 2) ltac:(lia)) ltac:(fold p; unfold priceOf in *; lia)) as Step.
  rewrite (N2Nat.id g) in Step. exact Step.
Qed.
(* THE PRICE OF A LEVEL from visit i on. This visit reads its own blanks, and the register that dies behind the last visit uses its toll more.
   The visits live on what they leave each other, so the death leaves the rest of the gap of visit i. *)
Definition startPrice (i n : nat) : Z := visitV (S n) i + 6 * Z.of_nat (lp (S n)) + 24 + price_register.tollL (P0K (S n + 2)).
(* A row in front of the tail of level n pays the last turn there and the next level up to its death. *)
Definition rowPrice (n : nat) : Z := turnPrice n + startPrice 0 (S n).
Lemma start_pos n : 0 <= visitV (S n) 0 /\ 0 <= price_register.tollL (P0K (S n + 2)).
Proof.
  split; [|apply price_register.toll_nonneg].
  pose proof (proj1 (EV0_bd (S n) ltac:(lia))) as V. pose proof (Z.square_nonneg (p4 (lp (S n)))). lia.
Qed.
Lemma turn_pos n : 0 <= turnPrice n.
Proof.
  pose proof (proj1 (counter_levels.level_time (S n) ltac:(lia))) as T. pose proof (Z.square_nonneg (child_behind_parent.FF (2 * lp (S n) + 4))).
  pose proof (turn_low n). lia.
Qed.
Definition Lpin (n : nat) : side := register_view.pile (pinchK n).
Definition Lres (m : nat) : side := stopStack (S m) (seqA m).
Definition DthAt (m : nat) (irr : bool) (gd : nat) (R : side) : Q * tape :=
  let ka := (S m + 2)%nat in let i := if irr then 1%nat else 0%nat in
  sweep_round.CHr (list_read.leftFrom ka i (Lres m)) [] [Tp] (train_left.openTrain Short (size_level.P0K ka) gd R).
(* A level begins with visit 0 or with visit 1. All runs go through the same visits and stop on the same register. The list has a gap for visit 0 only if it ran. *)
Theorem at_death (irr : bool) n Fb R : let i := if irr then 1%nat else 0%nat in let p := lp (S n) in startPrice i n <= Z.of_N Fb ->
  exists g', Z.of_nat g' = Z.of_N Fb - startPrice i n /\
    counter_cycle.Start p (counter_cycle.visK p (seqA n) (startY (S n)) (landY (S n)) i) (visitP (S n) i) Fb R -[tm]->+ DthAt n irr g' R.
Proof.
  intros i p Hroom. set (P0 := P0K (S n + 2)). assert (I1 : (i <= 1)%nat) by (unfold i; destruct irr; lia). pose proof (counter_level_stop.kOf_ge2 (S n)). pose proof (counter_level_stop.kOf_par (S n)) as Kp.
  pose proof (visit_pos (S n) ltac:(lia) i ltac:(destruct (Nat.even (S n)); lia)) as V0. pose proof (price_register.toll_nonneg P0) as U0. unfold startPrice in *. fold p P0 in Hroom |- *.
  set (g := Z.to_nat (Z.of_N Fb - (visitV (S n) i + 6 * Z.of_nat p + 24 + price_register.tollL P0))). exists g. split; [lia|].
  assert (Pay : Z.of_nat (Z.to_nat (price_register.tollL P0) + g) = price_register.tollL P0 + Z.of_nat g) by lia.
  replace Fb with (visitU (S n) i + N.of_nat (4 + (Z.to_nat (price_register.tollL P0) + g)))%N by (unfold visitU; fold p; lia). rewrite counter_cycle.Start_split, lpow_add, Str_app_assoc.
  eapply progress_trans; [|exact (fall_free.dies false tE P0 (or_introl eq_refl) ltac:(unfold P0, P0K; lia) _ _ g R Pay)].
  eapply progress_evstep_trans; [exact (stop_real (S n) ltac:(lia) _ _ (seq_runs n) i I1 _)|]. apply list_read.visit_loop; lia.
Qed.
(* A regular level from its first row to its death. *)
Theorem pinch_death n (a : N) (G : nat) X : rowPrice n <= Z.of_N a -> exists gd : nat, Z.of_nat gd = Z.of_N a - rowPrice n /\
  Barr0 (retS (pinchK n) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  DthAt (S n) false gd (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha. destruct (start_pos (S n)) as (V0 & U0). unfold rowPrice in *.
  assert (P0 : 0 <= startPrice 0 (S n)) by (unfold startPrice; lia).
  set (g := Z.to_N (Z.of_N a - turnPrice n)). assert (Eg : Z.of_N a = turnPrice n + Z.of_N g) by lia. clearbody g.
  destruct (at_death false (S n) g (mk6 *> [S0]^^G *> X) ltac:(lia)) as (gd & Ed & R).
  exists gd. split; [lia|]. exact (progress_trans _ _ _ _ (pinch_seq n a g G X Eg) R).
Qed.
