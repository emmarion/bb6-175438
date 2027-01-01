(* The value of a register before each block of a train, and the bound on the counter that makes a window of digits enough. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require word_bounds.
From L3 Require Import register_size.
Local Open Scope Z_scope.
(* 1 + 16 + ... + 16^(j-1), with the sign reversed. This is also
   an inverse of 15 modulo 4^j. *)
Definition inv15 j := (1 - p4 (j+j)) / 15.
Lemma inv15_ok j : 15 * inv15 j + p4 j * p4 j = 1.
Proof.
  unfold inv15. rewrite p4plus. induction j as [|j IH]; [reflexivity|].
  rewrite fourS. set (x := p4 j) in *.
  replace (1 - 4 * x * (4 * x)) with (1 - x * x + (-x * x) * 15) by ring.
  rewrite Z.div_add by lia. lia.
Qed.
Local Close Scope Z_scope.
