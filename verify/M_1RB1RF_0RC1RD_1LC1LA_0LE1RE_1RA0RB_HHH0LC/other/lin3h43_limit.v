From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e92_crossz lin3e546_gate lin3e547_bounds lin3h17_e546_gate lin3h17_limit.
Local Open Scope Z_scope.
Lemma pK_nine : pK 9=2009767.
Proof.
 pose proof (uK_l 9 ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l.
 change (Z.of_nat 9) with 9 in Y. lia.
Qed.
Theorem nine_regular Q : Z.of_nat Q<=54312 -> lin3e546_gate.rootLimit 9 Q.
Proof. intro H. apply safe_date;[lia|]. rewrite pK_nine. change (Z.of_nat 9) with 9. lia. Qed.
Theorem nine_limit Q : Z.of_nat Q<=54312 -> @lin3h17_e546_gate.rootLimit true 9 Q.
Proof. intro H. exact (origin_limit 9 Q ltac:(lia) (nine_regular Q H)). Qed.
