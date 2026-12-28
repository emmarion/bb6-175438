From L3 Require Import e112_to_e216_room e15_to_e17_bval e210_to_e690_price e225_to_e226_exit e50_to_e87_run.
Import lin3e17_val lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e82_word lin3e93_sweep.
Import lin3e213_train lin3e214_end lin3e216_room lin3e233_middle lin3e233_word lin3e233_mark lin3e208_marker lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition z3 (q p:nat) := (S p+S q)%nat.
Definition train3 p I := trv (S (S p)) (shift0 I).
Lemma train3_range q p I : scales3 q p -> middle q I ->
 let z:=z3 q p in let J:=train3 p I in
 bres J=2%nat /\ p4 z<=8*J /\ J<=3*p4 z.
Proof.
 intros H (L & U) z J. split;[apply bres_trv|].
 destruct (spread3 _ _ H) as (_ & _ & D).
 pose proof (trv_formula (S (S p)) (shift0 I)) as E. fold (train3 p I) J in E.
 assert (K:I<=shift0 I<=I+6) by (unfold shift0;destruct (Nat.even (bres I));lia).
 unfold z,z3. rewrite p4plus,!fourS. rewrite !fourS in E.
 pose proof (four_pos p).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) L).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) U).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) D).
 nia.
Qed.
Theorem sweep3 q p I :
 scales3 q p -> middle q I ->
 vtrain (firstOdd q I) (dtsN (S (S p)))=Some (firstOdd (z3 q p) (train3 p I)).
Proof.
 intros H M. destruct (train3_range _ _ _ H M) as (_ & T & _).
 pose proof (four_pos (z3 q p)).
 destruct (spread3 _ _ H) as (A & B & D).
 unfold firstOdd,z3,train3. replace (S p+S q)%nat with (S (S p)+q)%nat by lia.
 apply shifted_train;[|rewrite fourS|rewrite !fourS|unfold train3 in T];
   unfold scales3,middle in *;lia.
Qed.
Lemma end3_price q p : scales3 q p ->
 let z:=z3 q p in
 4*(mdZ (Z.of_nat z)+1)+12*Z.of_nat z+400<=p4 p /\ 16*p4 p<=p4 z.
Proof.
 intros (H & U) z. split.
 - pose proof (scale_square p H).
   assert (Z.of_nat z<=4*Z.of_nat p) by (unfold z,z3;lia).
   unfold mdZ. nia.
 - pose proof (compare_p4 (S (S p)) z ltac:(unfold z,z3;lia)) as A.
   rewrite !fourS in A. lia.
Qed.
