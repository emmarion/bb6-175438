From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e116_abs.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e214_end lin3e216_room lin3e233_middle lin3e233_word lin3e233_mark lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition z3 (q p:nat) := (S p+S q)%nat.
Definition train3 p I := trv (S p) (firstValue I p).
Theorem sweep3 q p I :
 scales3 q p -> middle q I ->
 vtrain (firstOdd q I) (dtsN (S (S p)))=Some (firstOdd (z3 q p) (train3 p I)).
Proof.
 intros H M. rewrite dtsN_S. cbn [vtrain]. rewrite (mark3 q p I H M).
 destruct (mark3_result _ _ _ H M) as (R & L & _).
 destruct (spread3 _ _ H) as (_ & _ & D).
 assert (A:thr p (lval [0%nat] (S q) (firstValue I p))=true).
 { apply thr_suff. rewrite <-p4_eq,fourS. unfold lval. rewrite R.
   change (hv [0%nat]) with 0. pose proof (four_pos p). lia. }
 unfold firstOdd. rewrite (vtrain_dts K1 (or_introl eq_refl) [0%nat] p (S q) _ R),A. reflexivity.
Qed.
Lemma train3_range q p I : scales3 q p -> middle q I ->
 let z:=z3 q p in let J:=train3 p I in
 bres J=2%nat /\ p4 z<=8*J /\ J<=3*p4 z.
Proof.
 intros H M z J. split;[apply bres_trv|].
 destruct (mark3_result _ _ _ H M) as (_ & L & U).
 destruct (spread3 _ _ H) as (_ & _ & D).
 pose proof (trv_formula (S p) (firstValue I p)) as E.
 fold (train3 p I) in E. fold J in E.
 unfold z,z3. rewrite p4plus. rewrite !fourS. rewrite fourS in E.
 pose proof (four_pos p).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) L).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) U).
 pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 p) ltac:(lia) D).
 nia.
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
