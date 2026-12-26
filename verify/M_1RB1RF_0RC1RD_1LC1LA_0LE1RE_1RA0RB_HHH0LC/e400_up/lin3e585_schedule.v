From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e573_guard lin3e568_cut lin3e550_first lin3e584_row lin3e584_plan lin3e584_cash lin3e584_test lin3e584_pass lin3e585_origin.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition entryDigits k y D q z :=
 initialCredit k z /\ exactCash (rowIndex z) (planned k y D q z).
Lemma first_entry k x y D q I :
 60<=k -> firstPrice k x -> firstThird k x y -> nextHeight k+3<=I ->
 entryDigits k y D q 0.
Proof.
 intros K X Y C.
 destruct (initial_cash k x y I D q K X Y C) as [A B].
 split;[exact (take_credit k y D q 0 A B)|].
 rewrite initial_plan. exact (fourth_digits k x y I K X Y C).
Qed.
