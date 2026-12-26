From L3 Require lin3z06_k5.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e63_step lin3e72_ind lin3e106_ea lin3e77_real lin3e77_i5 lin3e74_rec lin3e64_end lin3e81_inst lin3e35_cst lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma count5 : lin3e63_step.kOf (seqL 2) = 1958%nat.
Proof. rewrite seq2_eq,setM_kOf. exact lin3z06_k5.k5v. Qed.
Lemma state_set m l a b fb :
 specO m (setM l a b) fb=specO m l fb.
Proof. unfold specO. rewrite setM_kOf. reflexivity. Qed.
Lemma state_any m l fb :
 (0<lin3e63_step.kOf l)%nat -> specO m l fb = specO m l 0.
Proof.
 intro H. unfold specO. destruct (lin3e63_step.kOf l);[lia|reflexivity].
Qed.
Lemma state5 fb : specO 3 (seqL 2) fb=Some (e4b_st,4%N).
Proof.
 rewrite seq2_eq,state_set,state_any;[exact spec5|rewrite lin3z06_k5.k5v;lia].
Qed.
Lemma upper_wake ns cw g u v : (cw<=23547)%N ->
 WkGen ns cw 1 (N.to_nat g) 7847 7849 15699 + u + v <=
 Z.of_N ns + Z.of_N g + u + v + 200000.
Proof.
 intro C. unfold WkGen. rewrite N_nat_Z.
 pose proof (kapG_le 2 7847) as L.
 change (Z.of_nat 7847) with 7847. change (Z.of_nat 7849) with 7849.
 change (Z.of_nat 15699) with 15699. change (3*N.of_nat 7847)%N with 23541%N in L.
 lia.
Qed.
Lemma seed_bound ns cw :
 ns=e4b_n -> (cw<=23547)%N ->
 WkGen ns cw 1 (N.to_nat e4b_G) 7847 7849 15699 +
 Z.of_N e4b_g2+Z.of_N e4_h <= p4 20000.
Proof.
 intros -> B. eapply Z.le_trans;[apply upper_wake;exact B|].
 vm_compute. discriminate.
Qed.
