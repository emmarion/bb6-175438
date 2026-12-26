From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require Import lin3e501_link lin3e492_quick.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma family28 : child_family 77 28 7 7.
Proof. vm_compute. repeat split;try discriminate;try lia. Qed.
Lemma family12 : child_family 38 12 3 6.
Proof. vm_compute. repeat split;try discriminate;try lia. Qed.
Lemma family20 : child_family 56 20 5 9.
Proof. vm_compute. repeat split;try discriminate;try lia. Qed.
Lemma before28 :
 forallb (fun k=>next_test_at k 28 7 7) (seq 6 71)=true.
Proof. vm_compute. reflexivity. Qed.
