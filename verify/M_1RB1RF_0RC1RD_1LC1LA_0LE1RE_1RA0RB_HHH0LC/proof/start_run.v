(* The run from the blank tape to the start of level 3. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require tape_walk counter_visit.
From L3 Require Import row_visit counter_table counter_step counter_levels frozen_word.
From L3 Require Import start_step.
From L3 Require start_number.
Import register_late machine_rules counter_seed counter_step_price tape_walk.
Local Open Scope N_scope.
Definition G3 : N := Z.to_N (price_register.AP 243 + 2 - counter_visit.visitP 1 0).

(* The frozen word on the far side and the start of level 3, written in runs. *)
Definition far3 : list run := tape_runs.wordRuns (frozen_first_round.fzcellsW 3835 ++ [S1]) [].
Lemma far3_den : den far3 0inf = frozen_word.fzB 3835 ([S1] *> 0inf).
Proof. unfold far3. rewrite tape_runs.wordRuns_den, Str_app_assoc, frozen_first_round.fzcellsW_eq. reflexivity. Qed.
Definition trainOf q g R : list run := start_train_move.trainRuns (register_jump.LpN q) q ((S1, 12) :: (S0, 1) :: (S1, 2) :: (S0, g) :: R).
Lemma trainOf_den q g R r : den (trainOf q g R) r = train_left.train train_left.Long q (N.to_nat g) (den R r).
Proof. exact (start_train_move.trainRuns_den q _ r). Qed.
Definition runs3 : rcfg :=
  (C, lmL (tokensA 1 tail3 time3), S1, memW 243 ++ (S0, G3) :: trainOf 242 start_number.Fb00_e2 far3).
Lemma runs3_den : denoteAt runs3 0inf 0inf = counter_level_three.start3.
Proof.
  unfold runs3. unfold counter_level_three.start3, counter_pass.counter_cycle.Start, row_visit.freshReg. change (S (lp 1)) with 243%nat.
  rewrite (member_frame 243).
  cbn [den]. rewrite trainOf_den, far3_den. unfold G3. rewrite Z_N_nat. reflexivity.
Qed.
Lemma run3 : steps BlankEnd 5362067 rc0 = runs3.
Proof. vm_cast_no_check (eq_refl runs3). Time Qed.
Theorem blank_start3 : c0 -[tm]->* counter_level_three.start3.
Proof. rewrite <- runs3_den, <- denote_rc0. exact (run_blank _ _ _ run3). Qed.
