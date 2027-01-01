(* The frozen word that a V register of an even level leaves, and small facts on blank tape. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require register_jump register_round size_level sweep_round sweep_tape walk_left_end.
Import ListNotations.
Import sweep_tape sweep_round register_round register_jump size_level.
Definition fzVw (P : nat) : list rt := enc (fst (regD None [] (blk P (Lp P - 1)))).
Definition fzV (P : nat) (r : side) : side := [1;1;1;1;1;1;1] *> rs (fzVw P) (tc (vtail (blk P (Lp P - 1))) *> r).
Local Open Scope Z_scope.
Theorem kap1_Sq ka : (3 <= ka)%nat -> kapG 1 (S (2 * P0K ka + 5)) = (N.of_nat (2 * P0K ka + 5) + 1)%N.
Proof. intro H. pose proof (steady_P (ka - 1) (2 * P0K ka + 5) ltac:(lia) ltac:(unfold P0K, lK; lia) (S (2 * P0K ka + 5)) 1%N). lia. Qed.
