From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e492_quick.
Local Open Scope nat_scope.
Lemma early_window ka : 6<=ka<56 -> next_test_at ka 20 5 9=true.
Proof.
 intro K.
 assert (V:forallb (fun k=>next_test_at k 20 5 9) (seq 6 50)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in V. apply V. apply in_seq. lia.
Qed.
