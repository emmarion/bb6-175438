From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e136_gap lin3e17_any lin3k_phi lin3s7_blk lin3e82_word lin3e138_frz1c lin3e136_dv lin3e213_train lin3e609_zero lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma zero_length p : 1<=p ->
 length (fz1L p 0)=6*p+N.to_nat (cellsW (rearBlock p))+18.
Proof.
 intros P. set (X:=[pA]). assert (N:X<>[]) by discriminate. destruct (rearBlock_facts p P) as (_ & L & _).
 pose proof (zero_cost p X P N) as C.
 rewrite cl_P in C by (try discriminate;reflexivity).
 rewrite cl_V in C by (try reflexivity;assumption).
 change (hc [0]) with 3 in C. change (tlen (kT K1)) with 1 in C.
 unfold joinedWord in C. rewrite length_app,cellsW_app in C.
 cbn [length cellsW ccl] in C. rewrite L in C. lia.
Qed.
Definition jointValue p I :=
 (p4 p*(16*I+32)+4*Z.of_nat p+11-Z.of_nat (length (fz1L p 0)))%Z.
Lemma zero_value p X : 1<=p -> X<>[] ->
 Ew (joinedWord p X)=jointValue p (Ew X).
Proof.
 intros P N. destruct (rearBlock_facts p P) as (_ & L & _ & E).
 rewrite fourS in E. unfold jointValue,joinedWord.
 rewrite (zero_length p P).
 change (pC :: pA :: rearBlock p) with ([pC;pA] ++ rearBlock p).
 rewrite Ew_app,Ew_app,!length_app,L.
 change (Ew [pC;pA]) with 28%Z.
 replace (Z.of_nat (length [pC;pA]+p)) with (Z.of_nat p+2)%Z by (cbn [length];lia).
 rewrite Z.pow_add_r by lia. rewrite <-p4_eq.
 change (4^2)%Z with 16%Z. ring_simplify. lia.
Qed.
