From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e223_place lin3e230_fire lin3e93_sweep.
Local Open Scope Z_scope.
Definition loadedW ka v :=
 256*p4 (third ka)<=Z.of_nat v /\
 2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat v.
Lemma wide_load ka v : (6<=ka)%nat -> loadedW ka v ->
 256*p4 (third ka)<=Z.of_nat v /\
 2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat v.
Proof. intros _ H. exact H. Qed.
