From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require Import lin3e227_relay lin3e223_place lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation lineT ka J := (balanceAt ka (17+8*J) (2+2*J)) (only parsing).
From L3 Require Import lin3e216_room lin3e213_train lin3e214_end lin3e221_loop lin3e224_cross lin3e225_path lin3e226_train lin3e226_space.
Lemma entry_funds n y :
 let P:=upperP (level n) in
 p4 (exitSize n)<=Z.of_nat y -> 2048*(p4 P*p4 P)<=Z.of_N (N.of_nat (y-2)).
Proof.
 intros P Y.
 assert (Q:(S (S (S (S (S (S (S (P+P)))))))<=exitSize n)%nat).
 { unfold exitSize,trainExit,qHigh,childP. fold P. lia. }
 pose proof (compare_p4 _ _ Q) as H. rewrite !fourS,p4plus in H.
 pose proof (four_pos P) as F.
 assert (A:1<=p4 P*p4 P) by nia.
 clear - Y H A. lia.
Qed.
