From L3 Require Import e21_to_e196_balance e83_to_e105_model.
From Coq Require Import Arith ZArith Lia.
From L3 Require lin3e134_tok.
Import lin3e35_kap lin3e83_law lin3e134_tok.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma last_exp ka : (3<=ka)%nat -> 8<=expZ (listEnd ka-1) 2.
Proof. intro K. pose proof (lin3e78_old.list_long ka K). unfold expZ. lia. Qed.
Lemma final_scale ka : (3<=ka)%nat ->
 2^pK ka=2^expZ (listEnd ka-1) 2*(uK ka*(if Nat.even ka then 131072 else 524288)).
Proof.
 intro K. pose proof (last_exp ka K) as H. set (i:=(listEnd ka-1)%nat) in *.
 assert (E:pK ka=expZ i 2+2*Z.of_nat ka+(if Nat.even ka then 17 else 19)).
 { pose proof (lin3e78_old.strip_length ka K). pose proof (lin3e78_old.list_long ka K). unfold pK,expZ,i. destruct (Nat.even ka);lia. }
 rewrite E,!Z.pow_add_r by (destruct (Nat.even ka);lia).
 rewrite Z.pow_mul_r by lia. change ((2^2)^Z.of_nat ka) with (uK ka).
 rewrite <-Z.mul_assoc. destruct (Nat.even ka);reflexivity.
Qed.
