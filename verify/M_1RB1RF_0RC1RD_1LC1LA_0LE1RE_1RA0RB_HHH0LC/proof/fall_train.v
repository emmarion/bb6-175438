(* A register falls through a train of markers: one rule gives its value behind each marker, and behind the train it is again a register in a gap. *)
(* ONE FALL. At a marker in front of the gap H the price of a register goes on by Y -> 4 Y - H - 2, whatever the register was (one_mark). The fall works on raw
   digits: each marker is one row of the table raw_table.read_raw, for both tails that a register can have, t1 when it comes from the left and tE for the child
   of an overflowed parent. The register behind the train is a string of raw digits as well (fall_early.leaves), and nobody needs its letters.
   The start of the proof, which Coq evaluates, crosses its trains by the same rule (start_train_move.go_ok). *)
From L3 Require fall_early child_behind_parent.
From L3 Require raw_table reading_step.
From L3 Require Import frozen_word.
From L3 Require Import digit_repair.
From L3 Require Import word_value start_train_cross.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
Import ListNotations.
Import contact_child_words frozen_word register_state reading_table raw_register raw_table machine_rules sweep_round register_round register_jump tape_walk word_block word_value(Ew, edg)
 contact_word start_train_cross register_cells price_register register_head digit_repair fall_early word_cell_count.
Local Open Scope Z_scope.

(* THE FALL. From here on the register is a string of raw digits (raw_register), a marker is one row of the table (raw_table.read_raw),
  and nothing settles on the way. *)
(* Room for a fall: the price behind the train is still above every reading. *)
Definition ample n M Y := (2 | Y) /\ (1 <= M)%nat /\ 280 <= afterValue n Y /\ 5 * Z.of_nat (M + n) <= p4 n.
(* An even price of at least 8/15 of the train is ample. *)
Lemma long_ample n M Y : (7 <= n)%nat -> (1 <= M <= n + 3)%nat -> (2 | Y) -> 8 * p4 n <= 15 * Y -> ample n M Y.
Proof.
  intros N7 MN Ev Low. pose proof (compare_p4 7 n N7 : 16384 <= p4 n) as Q.
  assert (Lin : 10 * Z.of_nat n + 15 <= p4 n) by (clear - N7; induction N7 as [|n N IH]; [change (p4 7) with 16384; lia|rewrite fourS; lia]).
  pose proof (fall_price n Y) as F. replace (15 * (p4 n * Y)) with (p4 n * (15 * Y)) in F by ring.
  assert (D : 1 <= 15 * Y - 8 * p4 n) by (destruct (Z.eq_dec (15 * Y) (8 * p4 n)) as [E|E]; [exfalso; rewrite E in F; clear - F; lia|lia]).
  split; [exact Ev|]. split; [lia|]. split; [clear - F D Q; nia|lia].
Qed.
(* ONE MARKER in front of a gap g. Whatever the register is, its value less its gap goes on by I -> 4 I + 4 - g, if 24 is left for the repair of its digits. *)
Lemma one_mark k Hd M I g : k <> KV -> hok Hd = true -> (1 <= M)%nat -> (2 | I) -> 24 <= whole Hd M I -> (6 <= g)%nat ->
  StepD false (k, Hd, M, I) (fun r => mk6 *> [S0]^^g *> r) (fun r => r) g (k, Hd, S M, 4 * I + 4 - Z.of_nat g).
Proof.
  intros K HH M1 [v Ev] V G. assert (B : (bres I = 0 \/ bres I = 2)%nat) by (rewrite Ev; unfold bres; lia).
  assert (E : reading_table.reads k Mark (bres I) = Some (Row k false 1 4)) by (destruct k; try contradiction; destruct B as [-> | ->]; reflexivity).
  pose proof (reading_table.asks k Mark (bres I) ltac:(lia)).
  refine (read_raw k Hd M I Mark g _ E HH M1 _ _ _ _); [discriminate|lia|unfold whole in *; lia|discriminate].
Qed.
(* A whole train by the price in front of it: reading_step.exact_train for a register with a head digit. *)
Theorem marks k n M Y : k <> KV -> (2 | Y) -> 280 <= afterValue n Y ->
  StepD false (priced k M Y) (trainR (dts n)) (fun r => r) 0 (priced k (n + M) (afterValue n Y)).
Proof.
  intros K [v Ev] Low. pose proof (absI_train n (Y - 2)) as E. pose proof (absI_train n (Y - 2 - p4 (S M))) as F. cbv zeta in E, F.
  assert (J : afterValue n Y - 2 - p4 (S (n + M)) = absI (Y - 2 - p4 (S M)) (dtsN n)) by (unfold afterValue; replace (S (n + M)) with (n + S M)%nat by lia; rewrite p4plus; lia).
  assert (L : 278 <= register_state.lval [1%nat] (M + n) (absI (Y - 2 - p4 (S M)) (dtsN n))) by (unfold lval; cbn [hv]; rewrite <- J, (Nat.add_comm M n); lia).
  pose proof (reading_step.exact_train k [1%nat] n K eq_refl M (Y - 2 - p4 (S M)) ltac:(left; rewrite Ev, fourS; exists (v - 1 - 2 * p4 M); ring) ltac:(lia) (fun _ => L)) as T.
  unfold priced. rewrite J, (Nat.add_comm n M), <- dts_dtsN. exact (reading_step.step_raw _ _ _ _ T).
Qed.
(* A train and the word w behind it, by the price in front of them: the row e of w is the same for both even residues. *)
Theorem fall_word k n M Y w e g : k <> KV -> (2 | Y) -> 280 <= afterValue n Y -> (1 <= M)%nat -> (2 <= n + M)%nat -> (6 <= g)%nat ->
  reading_table.reads k w 0 = Some e -> reading_table.reads k w 2 = Some e -> plus e <> 28 ->
  StepD false (priced k M Y) (train w n g) (fun r => r) g (next e (priced k (n + M) (afterValue n Y)) (Z.of_nat g)).
Proof.
  intros K Ev Low M1 L2 G E0 E2 P. refine (step_join _ _ _ _ _ _ _ _ _ (step_front _ _ _ _ _ _ (marks k n M Y K Ev Low)) _).
  pose proof (fall_price n Y) as FP. unfold priced. set (I := afterValue n Y - 2 - p4 (S (n + M))) in *.
  assert (B : (bres I = 0 \/ bres I = 2)%nat) by (unfold bres, I; rewrite fourS; destruct Ev as [v ->]; clear - FP; lia).
  pose proof (reading_table.asks k w (bres I) ltac:(clear - B; lia)).
  apply (read_raw k [1%nat] (n + M) I w g e); [destruct B as [-> | ->]; assumption|reflexivity|lia|lia|lia|unfold whole, I in *; cbn [length]; lia|contradiction].
Qed.
(* THE FALL OF A REGISTER WITH THE TAIL t1. At the end of the train it becomes a shorter register, which reads the first blanks behind the train
  (fall_early.leaves).
   A merge, a fresh register and a shorter child read their end here. *)
Theorem long_fall n P Y X C0 : let M := S P in ample n M Y -> Y <= 2 * p4 (S M) -> stands P Y X C0 ->
  leaves (M + n + 3) (exitV n M Y) (X - Y - 2 * Z.of_nat M - 6 * Z.of_nat n - 8 + Z.of_nat (trainMass n)) (fun g l rr => C0 l (train Long n (N.to_nat g) rr)).
Proof.
  intros M A Up (x & G & q & R & _ & Cn & At). fold M in R, Cn, At. pose proof A as (Ev & M1 & Low & Lin).
  (* the price is far below the top of the range *)
  assert (Top : 24 * Z.of_nat (n + M) + 200 <= 32 * (2 * p4 (S (n + M)) - afterValue n Y)).
  { pose proof (fall_price n Y) as FP. rewrite <- Nat.add_succ_r, p4plus. clear - FP Up Lin M1. pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 n) ltac:(lia) Up). nia. }
  set (Z0 := afterValue n Y) in *.
  assert (EV : exitV n M Y = 32 * (2 * p4 (S (n + M)) - Z0) + 12) by (unfold exitV; fold Z0; rewrite (Nat.add_comm M n); ring).
  split; [lia|]. intros g Hg s.
  assert (N1 : (1 <= n)%nat) by (destruct n; [change (p4 0) with 1 in Lin|]; lia).
  destruct (fall_word K1 n M Y Long _ (N.to_nat g) ltac:(discriminate) Ev Low M1 ltac:(lia) ltac:(lia) eq_refl eq_refl ltac:(discriminate) x G R) as (z & G' & j & Rz & Big & Go).
  pose proof (run_cells _ _ _ _ _ _ _ _ _ _ _ _ (word_train Long n (N.to_nat g)) word_id (fun l r => Go l q r)) as C. fold Z0 in Rz, C, Go.
  assert (E : next (Row KE true 3 (-96)) (priced K1 (n + M) Z0) (Z.of_nat (N.to_nat g)) = s).
  { unfold s, priced, next. cbn [turn kind more plus margin_range.zl]. change (p4 3) with 64. rewrite N_nat_Z, EV, fourS.
    f_equal; [f_equal|]; [lia|clear; lia]. }
  rewrite E in Rz, C, Go. exists z, (j + q)%nat, G'. split; [exact Rz|]. split; [lia|]. split; [cbn [length cells Dd] in C; lia|].
  intros l rr. rewrite At. apply Go.
Qed.
