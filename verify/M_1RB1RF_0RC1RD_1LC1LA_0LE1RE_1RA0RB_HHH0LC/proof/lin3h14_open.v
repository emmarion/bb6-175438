From L3 Require Import e112_to_e216_room e197_to_e356_size e210_to_e690_price e221_to_e308_gate e225_to_e226_exit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e93_sweep.
Import lin3e227_relay lin3e223_place lin3e93_sweep.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation lineT ka J := (balanceAt ka (17+8*J) (2+2*J)) (only parsing).
From L3 Require lin3e221_loop.
Import lin3e216_room lin3e213_train lin3e214_end lin3e221_loop lin3e224_cross lin3e225_path lin3e226_train lin3e226_space.
Lemma entry_bound n e y :
 let P:=upperP (level n) in
 (exitSize n<=e)%nat -> p4 e<=Z.of_nat y -> 2*(2+3072*(p4 P*p4 P))<=Z.of_nat y.
Proof.
 intros P E Y.
 assert (Q:(S (S (S (S (S (S (S (P+P)))))))<=e)%nat).
 { unfold exitSize,trainExit,qHigh,childP in E. fold P in E. lia. }
 pose proof (compare_p4 _ _ Q) as H. rewrite !fourS,p4plus in H.
 pose proof (four_pos P) as F.
 assert (A:1<=p4 P*p4 P) by nia.
 clear - Y H A. lia.
Qed.
