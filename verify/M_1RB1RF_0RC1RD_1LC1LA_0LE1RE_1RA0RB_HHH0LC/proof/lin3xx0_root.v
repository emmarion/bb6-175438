(* Converting powers of four and cancelling odd factors. *)
From Coq Require Import ZArith Arith Lia Znumtheory Zpow_facts.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.

Lemma pow4_two n : 0<=n -> 4^n=2^(2*n).
Proof. intro N. rewrite Z.pow_mul_r by lia. reflexivity. Qed.
Lemma odd_rel v m : 0<=v -> Z.odd m=true -> rel_prime (2^v) m.
Proof.
 intros V O. apply rel_prime_sym. apply Zpow_facts.rel_prime_Zpower_r;[exact V|]. apply Zgcd_1_rel_prime.
 rewrite Z.gcd_comm,<-Z.gcd_mod by lia. rewrite Zmod_odd,O. reflexivity.
Qed.
