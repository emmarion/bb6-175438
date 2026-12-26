From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3e35_wok.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition core (n:nat) := repeat pC n ++ [lin3k_phi.pA;pC;pB;lin3k_phi.pA;pC;pC;lin3k_phi.pA].
Definition lead (d:nat) :=
 match d with
 | 0%nat => [pC;pB;pD;pD;pB]
 | 1%nat => [pD;pC;pB;pD;pD;lin3k_phi.pA]
 | 2%nat => [pB;pD;pC;pB;pD;pC;lin3k_phi.pA]
 | 3%nat => [pD;pB;pD;pC;pB;pC;pC;lin3k_phi.pA]
 | 4%nat => [pD;pD;pB;pD;pC;lin3k_phi.pA;pC;pC;lin3k_phi.pA]
 | 5%nat => [pD;pD;pD;pB;pD;pB;lin3k_phi.pA;pC;pC;lin3k_phi.pA]
 | 6%nat => [pD;pD;pD;pD;pB;pC;pB;lin3k_phi.pA;pC;pC;lin3k_phi.pA]
 | S (S (S (S (S (S (S n)))))) => repeat pD 5 ++ core n
 end.
Definition prefix_word d m t := lead d ++ altT t m.
Lemma core_length n : length (core n)=(n+7)%nat.
Proof. unfold core. rewrite length_app,repeat_length. reflexivity. Qed.
Lemma lead_length d : length (lead d)=(d+5)%nat.
Proof.
 do 7 (destruct d as [|d];[reflexivity|]). cbn [lead].
 rewrite length_app,repeat_length,core_length. lia.
Qed.
Lemma core_value n : 15*Tv (core n)=514660+20*4^N.of_nat (7+n).
Proof.
 induction n as [|n IH];[reflexivity|].
 change (15*(1*4^N.of_nat (S (length (core n)))+Tv (core n))=514660+20*4^N.of_nat (7+S n)).
 rewrite core_length. replace (S (n+7)) with (7+S n)%nat by lia.
 replace (7+S n)%nat with (S (7+n)) by lia.
 rewrite Nat2N.inj_succ,N.pow_succ_r'. lia.
Qed.
Definition extra d := match d with O => 120 | S O => 30 | _ => 0 end.
Lemma lead_value d :
 15*Tv (lead d)+extra d*4^N.of_nat (S (length (lead d)))=514660+20*4^N.of_nat d.
Proof.
 do 7 (destruct d as [|d];[reflexivity|]).
 cbn [lead repeat app extra N.mul_0_l].
 change (15*Tv (core d)+0=514660+20*4^N.of_nat (7+d)).
 rewrite core_value. lia.
Qed.
Lemma lead_nf d : NF (lead d).
Proof.
 do 7 (destruct d as [|d];[repeat constructor|]).
 cbn [lead repeat app]. do 5 (constructor;[reflexivity|]).
 induction d as [|d IH];[repeat constructor|].
 change (NF (pC::core d)). constructor;[reflexivity|exact IH].
Qed.
