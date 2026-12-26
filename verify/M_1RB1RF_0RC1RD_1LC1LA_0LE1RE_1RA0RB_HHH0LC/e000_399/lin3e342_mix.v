From L3 Require lin3e123_data lin3e223_place lin3e332_result lin3e336_object lin3e338_stack lin3e340_item lin3e340_pack lin3e342_fold lin3e38_lvl.
From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e336_object lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e123_data lin3e340_pack lin3e340_item lin3e338_stack lin3e342_fold lin3e332_result.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition final_three := next119::tl old7.
Definition border := mixed_class (upperP 5) (PL 5 2) 3 15.
Definition after_word := six_classes++(border::final_three).
Lemma split_aligned : aligned 0%Z =
 known5 ++ (M 3 62792 62793 :: B 31395 3 125588 125589 :: after_word).
Proof.
 assert (N:N.of_nat (upperP 5)=62792%N) by (vm_compute;reflexivity).
 assert (Z1:Z.of_nat (upperP 5)=62792%Z) by lia.
 assert (N2:N.of_nat (PL 5 2)=251176%N) by (vm_compute;reflexivity).
 assert (Z2:Z.of_nat (PL 5 2)=251176%Z) by lia.
 unfold after_word,border,six_classes,row_class,mixed_class,labels.
 rewrite N,N2,Z1,Z2. reflexivity.
Qed.
Local Opaque lin3e339_middle.next_marks lin3e339_middle.next_pay lin3e339_entry.first_three lin3e340_dated.paid195 lin3e340_class.mark lin3e336_rows.marks_ok lin3e336_rows.end_ok lin3e316_place.behind.
