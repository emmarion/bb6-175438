From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition core3 (n:nat) := repeat pC n ++ [lin3k_phi.pA;pC;pB;pB;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA].
Definition lead3 (d:nat) :=
 match d with
 | 0%nat => [pD;pC;pD;pC;pB]
 | 1%nat => [pC;pD;pC;pD;pC;lin3k_phi.pA]
 | 2%nat => [pB;pC;pD;pC;pD;pB;lin3k_phi.pA]
 | 3%nat => [pB;pB;pC;pD;pC;pC;pB;lin3k_phi.pA]
 | 4%nat => [pC;pB;pB;pC;pD;pB;pC;pB;lin3k_phi.pA]
 | 5%nat => [pC;pC;pB;pB;pC;pC;pB;pC;pB;lin3k_phi.pA]
 | 6%nat => [pD;pC;pC;pB;pB;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | 7%nat => [pB;pD;pC;pC;pB;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | 8%nat => [pD;pB;pD;pC;pC;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | 9%nat => [pD;pD;pB;pD;pC;pB;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | 10%nat => [pD;pD;pD;pB;pD;pB;pB;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | 11%nat => [pD;pD;pD;pD;pB;pC;pB;pB;lin3k_phi.pA;lin3k_phi.pA;pB;pC;pB;pC;pB;lin3k_phi.pA]
 | S (S (S (S (S (S (S (S (S (S (S (S n))))))))))) => repeat pD 5 ++ core3 n
 end.
Definition carry3 (d:nat) : N := match d with
 | 0%nat => 128295
 | 1%nat => 32070
 | 2%nat => 8010
 | 3%nat => 1995
 | 4%nat => 495
 | 5%nat => 120
 | 6%nat => 30
 | _ => 0 end.
Lemma core_length3 n : length (core3 n)=(n+12)%nat.
Proof. unfold core3. rewrite length_app,repeat_length. reflexivity. Qed.
Lemma lead_length3 d : length (lead3 d)=(d+5)%nat.
Proof.
 do 12 (destruct d as [|d];[cbn;lia|]). cbn [lead3].
 rewrite length_app,repeat_length,core_length3. lia.
Qed.
Lemma core_value3 n : 15*Tv (core3 n)=525500500+20*4^N.of_nat (12+n).
Proof.
 induction n as [|n IH];[reflexivity|].
 change (15*(1*4^N.of_nat (S (length (core3 n)))+Tv (core3 n))=525500500+20*4^N.of_nat (12+S n)).
 rewrite core_length3. replace (S (n+12)) with (12+S n)%nat by lia.
 replace (12+S n)%nat with (S (12+n)) by lia.
 rewrite Nat2N.inj_succ,N.pow_succ_r'. lia.
Qed.
Lemma lead_value3 d :
 15*Tv (lead3 d)+carry3 d*4^N.of_nat (S (length (lead3 d)))=525500500+20*4^N.of_nat d.
Proof.
 do 12 (destruct d as [|d];[reflexivity|]).
 cbn [lead3 repeat app carry3 N.mul_0_l].
 change (15*Tv (core3 d)+0=525500500+20*4^N.of_nat (12+d)).
 rewrite core_value3. lia.
Qed.
Lemma lead_nf3 d : NF (lead3 d).
Proof.
 do 12 (destruct d as [|d];[repeat constructor|]).
 cbn [lead3 repeat app]. do 5 (constructor;[reflexivity|]).
 induction d as [|d IH];[repeat constructor|].
 change (NF (pC::core3 d)). constructor;[reflexivity|exact IH].
Qed.
