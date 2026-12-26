From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e572_step lin3e565_seed lin3e565_tail lin3e521_scale lin3e566_law lin3e572_depth lin3e578_four lin3e573_guard lin3e574_hit lin3e584_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint amount k z :=
 match z with
 | 0=>nextBase (highD k) (thirdValue k 0)
 | S t=>nextBase (profile k t) (amount k t)
 end.
Fixpoint altitude k z :=
 match z with
 | 0=>nextHeight k
 | S t=>dvHeight (dP (profile k t)) (altitude k t)
 end.
Definition visits D q z := Nat.iter (D-z) thirdDate q.
Definition allowance y D q z :=
 match z with 0=>thirdLength y | S _=>visits D q z end.
Definition planned k y D q z :=
 rowDataOf (profile k z) (amount k z) (allowance y D q z) (altitude k z).
Lemma initial_plan k y D q : planned k y D q 0=fourthData k y.
Proof. unfold planned. rewrite profile_zero. reflexivity. Qed.
