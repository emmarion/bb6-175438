(* The first level, run by Coq, and the size of the time of a level. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require child_behind_parent child_lives counter_stop register_climb register_late register_round.
From L3 Require Import counter_level counter_pass counter_table register_size.

Module counter_step_price.
Import register_late counter_pass counter_seed counter_level counter_cycle counter_stop child_behind_parent counter_level_numbers.
Definition tp2 : N := 0x1777777777777744c4cccca501111aa%N.
(* The first level has no tail. *)
Definition t2 : Z := Z.of_N tp2 - 183.
Definition tail3 : list N := stepTail false 0 (tokensA 0 [] t2).
Definition time3 : Z := stepTime false 0.
(* THE BASE of the levels, run by Coq: the number of steps from one return at the left end to the next register, each run
   from the least gap that it needs. *)
Theorem st3 : lvSt 1 (tokensA 1 tail3 time3) (tokensB 1 tail3 time3).
Proof.
  apply (seed_runs (lp 1) (startY 1) (landY 1) (tokensA 1 tail3 time3) (tokensB 1 tail3 time3) (Z.to_N (firstRow (lp 1) (startY 1) (landY 1) 0)) 335438 330458);
    try match goal with |- (_ <= _)%Z => apply Z.leb_le end; match goal with |- _ = ?x => vm_cast_no_check (eq_refl x) end.
Qed.
Local Open Scope Z_scope.
Lemma FF_P4 p : FF (2 * p + 4) = 4096 * (p4 p * p4 p).
Proof.
  unfold FF. replace (2 * p + 4 + 2)%nat with (2 * p + 6)%nat by lia.
  rewrite double_power. reflexivity.
Qed.
Definition price_range F t :=
  F * F + 6 <= t /\ 4 * F ^ 2 + 100 * F <= 3 * t <= 5 * F ^ 2 - 100 * F.
Lemma table_price p a R : let F := FF (2 * p + 4) in 1 <= a -> 1000000 * (a + 1) <= F -> 0 <= R <= 20 * F ->
  price_range F (childPrice (2 * p + 4) (80 * a + 26) + R).
Proof.
  intros F A F0 RR. pose proof (child_price (2 * p + 4) (80 * a + 26)) as E. fold F in E. unfold price_range. rewrite !Z.pow_2_r.
  assert (1000000 * F <= F * F) by (apply Z.mul_le_mono_nonneg_r; lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ F ltac:(lia) F0). pose proof (Z.mul_nonneg_nonneg F a ltac:(lia) ltac:(lia)). lia.
Qed.
End counter_step_price.

Module counter_step.
Import register_climb counter_cycle register_late counter_level.
Local Open Scope Z_scope.
(* The value that the stop leaves is one that the child law takes. *)
Lemma child_value m : let p := lp m in (4 <= p)%nat /\ 15 * (landY m - 2) < 44 * p4 (S (2 * p + 4)).
Proof.
  intro p. pose proof (lp_pk m : S p = _) as E. cbn [pk] in E. pose proof (register_round.Lp_pos m). pose proof (child_lives.q4_lin (2 * p + 4) ltac:(lia)) as Q.
  unfold landY, aL. lia.
Qed.
End counter_step.
