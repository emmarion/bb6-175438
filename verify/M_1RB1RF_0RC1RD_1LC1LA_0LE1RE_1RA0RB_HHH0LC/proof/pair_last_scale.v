(* The exponent of the last pair of a level. *)
From L3 Require list_read token_formula.
From Coq Require Import Arith ZArith Lia.
From L3 Require token_tests.
Import size_level token_formula token_tests register_size.
Local Open Scope Z_scope.
Lemma last_exp ka : (3<=ka)%nat -> 8<=expZ (listEnd ka-1) 2.
Proof. intro K. pose proof (list_read.list_long ka K). unfold expZ. lia. Qed.
Lemma final_scale ka : (3<=ka)%nat ->
 2^pK ka=2^expZ (listEnd ka-1) 2*(p4 ka*(if Nat.even ka then 131072 else 524288)).
Proof.
 intro K. pose proof (last_exp ka K) as H. set (i:=(listEnd ka-1)%nat) in *.
 assert (E:pK ka=expZ i 2+2*Z.of_nat ka+(if Nat.even ka then 17 else 19)).
 { pose proof (list_read.strip_length ka K). pose proof (list_read.list_long ka K). unfold pK,expZ,i. destruct (Nat.even ka);lia. }
 rewrite E,!Z.pow_add_r by (destruct (Nat.even ka);lia).
 rewrite Z.pow_mul_r by lia. change ((2^2)^Z.of_nat ka) with (p4 ka).
 rewrite <-Z.mul_assoc. destruct (Nat.even ka);reflexivity.
Qed.
