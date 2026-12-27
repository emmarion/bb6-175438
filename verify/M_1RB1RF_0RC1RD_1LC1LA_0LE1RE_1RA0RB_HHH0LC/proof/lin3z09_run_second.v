From L3 Require Import c1_to_e25_sim z09_to_z09_at1330.
From BusyCoq Require Import Individual62.
From L3 Require lin3z09_script4 lin3z09_half lin3zq_state lin3zq_rest.
Import lin3s14_ltape lin3z09_script4 lin3zh_engine lin3z09_half lin3zq_state lin3zq_rest.
From Coq Require Import List NArith.
Import ListNotations.
(* Level 4's run goes on for 355 moves, from the state half, up to the row at chunk 440; there it stops.
   The kernel then tests the state: it has the form of that row, and the remainder at its right can be folded (lin3zq_state, lin3zq_rest).
   The rest of level 4 follows by laws (lin3zq_rest.state_rear).
   7,843 and 125,523 are hints: the sizes of the two frozen words in the remainder. *)
Definition x4e : lscfg := runN (skipn 2588 sc4) half.
Lemma x4e_test : state_test (rest_test 1022327) 5 (N.to_nat 267000) [7843;N.to_nat 125523] 1022327 x4e = true.
Proof. vm_cast_no_check (eq_refl true). Time Qed.
