(* Converting powers of four. *)
From Coq Require Import ZArith Arith Lia.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.

Lemma pow4_two n : 0<=n -> 4^n=2^(2*n).
Proof. intro N. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
