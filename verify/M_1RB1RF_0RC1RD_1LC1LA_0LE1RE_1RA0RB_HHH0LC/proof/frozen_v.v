(* A V register, one blank and a frozen word: the word wakes. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require digit_sum.
From L3 Require Import frozen_word.

Import machine_rules sweep_tape sweep_round register_round frozen_word digit_pass.
Local Open Scope nat_scope.
(* A register on the side t1 opens a word one pair further on. *)
Lemma life_open Y far beh N : OneLife Y far beh N -> forall D K l n r, dsc [] D = DEnd (0 :: K) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K)) ([S0]^^N *> beh r).
Proof.
  intros Life D K l n r HS. apply (touch_walk _ _ _ _ _ _ HS). rewrite stkL_stk.
  change (rev (0 :: K)) with (rev K ++ [0]). change (stk (1 :: rev K ++ [0])) with (stk ((1 :: rev K) ++ [0])). rewrite stk_snoc.
  eapply evstep_trans; [apply frozen_first_round.base2|]. eapply evstep_trans; [apply Life|]. exact (walk_digits (base l (3 + n)) (1 :: rev K) _ ltac:(discriminate)).
Qed.
Definition fzV (Y : list rt) (r : side) : side := [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r.
