From Coq Require Import ZArith.
Local Open Scope Z_scope.
Theorem big (z:Z) : (0<=?z)=true -> {n:nat | Z.of_nat n=z}.
Proof. intro H. exists (Z.to_nat z). apply Z2Nat.id. apply Z.leb_le. exact H. Qed.
