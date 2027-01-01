(* The value and the counter of a fresh register behind a train, as formulas in the gap. *)
From L3 Require Import counter_pass.
From L3 Require size_costs.
From L3 Require Import fall_train row_visit visit_landing register_size.
From BusyCoq Require Import Individual62 ES_v3.
Import machine_rules row_visit word_block counter_fall fall_early.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import train_left size_costs visit_landing.
Local Open Scope N_scope.
(* What a fresh register of M letters with the price Y leaves behind q markers: the value exitV q M Y and these units. *)
Definition exitB (q M : nat) (Y : Z) : Z := (6 * LN_ M + 2 * LN_ q - 8 - 2 * Z.of_nat (M + q) - Y)%Z.
Lemma exitV_4 q M Y : (exitV q M Y mod 4 = 0)%Z.
Proof. unfold exitV. lia. Qed.
(* THE CROSSING. No digit of the price is read. If the gap is 0 modulo 4, the first marker adds the digit C instead of Dp, and the price goes on by the same rule. *)
Theorem arrives M q Y : crosses q M Y -> leaves (M + q + 3) (exitV q M Y) (exitB q M Y) (fun g l rr =>
  freshReg M Y l (train train_left.Long q (N.to_nat g) rr)).
Proof.
  intros (QM & MQ & HG & Even & Low).
  assert (Even2 : (2 | Y)%Z) by (apply Zeven_bool_iff, Zeven_ex in Even as [x E]; exists x; lia).
  refine (leaves_from _ _ _ _ _ _ _ (fresh_fall q M Y (fall_train.long_ample q M _ ltac:(lia) MQ Even2 Low) ltac:(lia)) eq_refl _ (fun g l rr => evstep_refl _ _)).
  pose proof (register_cells.mass_formula q). pose proof (register_size.L_A q). unfold exitB, LN_. lia.
Qed.
(* The row that it leaves when it overflows is two blanks shorter than this. *)
Definition exitRow (q M : nat) (Y : Z) : Z := (exitV q M Y - Y + 6 * LN_ M + 2 * LN_ q + 10)%Z.
(* ONE MARKER MORE. A counter with the constant s takes the register from the price A to nextP M s A, and it then falls through one marker
   more. This multiplies its value by 16 and the rest of its row by 4, up to terms in s. *)
Definition nextP (M : nat) (s A : Z) : Z := (4 * A - 24 * p4 M - 3 * s + 6)%Z.
Theorem one_more q M s A : (exitV (S q) M (nextP M s A) = 16 * exitV q M A + 384 * (p4 q * (s - 2)) + 76 /\
  exitRow (S q) M (nextP M s A) - exitV (S q) M (nextP M s A) = 4 * (exitRow q M A - exitV q M A) + 3 * s - 28)%Z.
Proof.
  pose proof (exitV_15 q M A) as V. pose proof (exitV_15 (S q) M (nextP M s A)) as V'. pose proof (register_size.LpN_Z M) as LM.
  rewrite Nat.add_succ_r, !fourS, p4plus in *. unfold exitRow, LN_. rewrite (LpN_S q). unfold nextP in *.
  set (u := (p4 M)%Z) in *. set (v := (p4 q)%Z) in *. split; lia.
Qed.
(* So it overflows when it finds room for its whole life behind the train. In front of the left end this leaves a row that returns through the stack. *)
Theorem fresh_row M q Y K (g : N) PE f R : crosses q M Y -> (M + q + 3 = PE)%nat -> Z.of_N g = (exitV q M Y + spill PE + Z.of_nat f)%Z ->
  freshReg M Y (register_view.pile K) (train train_left.Long q (N.to_nat g) R) -[tm]->+
  walk_left_end.Barr0 (register_view.returned K ([S0]^^(Z.to_nat (exitRow q M Y - 2)) *> (register_cost.WOv PE ++ [S0]^^f) *> R)).
Proof.
  intros C <- E. destruct (leaves_ovf _ _ _ _ _ _ (arrives M q Y C) E) as (k & A & Run). eapply progress_trans; [exact (Run (register_view.pile K) [] R)|].
  replace (Z.to_nat _) with (3 + k)%nat by (unfold exitRow, exitB in *; lia). rewrite Str_app_assoc. exact (counter_word.back K _ _).
Qed.
