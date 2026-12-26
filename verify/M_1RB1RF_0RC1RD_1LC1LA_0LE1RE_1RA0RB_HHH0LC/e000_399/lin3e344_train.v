From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e331_unit lin3e0_fastphi lin3e38_lvl.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e123_tg lin3e336_rows lin3e340_pack lin3e51_vseg lin3e336_object lin3e342_fold lin3e123_data lin3e123_chk.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition long_train p := [DBt (N.of_nat p) 1;DBt 1 (N.of_nat (p-1));DBt 0 1].
Lemma long_segments p : 1<=p ->
 segsOK ([(6*LpF p)%N]++expand (unit_segs p)) (map toSeg (long_train p)).
Proof.
 intro B. unfold long_train,unit_segs. cbn [map toSeg]. rewrite !Nat2N.id.
 change (N.to_nat 0) with 0. change (N.to_nat 1) with 1.
 cbn [segsOK]. exists (dsegN 1 (p-1)++dsegN 0 1).
 split.
 - cbn [expand exps dsegN]. rewrite !Nat.add_0_r,app_nil_r. reflexivity.
 - exists (dsegN 0 1). split; [reflexivity|]. exists ([]:list N). rewrite app_nil_r. split;reflexivity.
Qed.
Definition high_item U P i j :=
 A (labels U i ++ labels P j ++ long_train P) 1 (4*Z.of_nat P+8) (4*Z.of_nat P+9).
Definition end_high P a :=
 inGZ a (1%nat,(2^(4*Z.of_nat P+8))%Z,(2^(4*Z.of_nat P+9))%Z).
Lemma high_class U P xs ys a :
 1<=P -> marks_ok U xs -> marks_ok P ys -> end_high P a ->
 inItB (pack_row P (xs++ys) a) (toIt (high_item U P (length xs) (length ys))).
Proof.
 intros B M H E. unfold pack_row,packA,high_item,A. cbn [toS toIt toOb inItB inOB].
 rewrite combined,explicit_gaps. split;[|exact E]. rewrite <- !app_assoc.
 apply put_marks;[exact M|]. apply put_marks;[exact H|exact (long_segments P B)].
Qed.
Lemma identify119 : next119=high_item (PL 5 2) (PL 5 3) 10 6.
Proof.
 assert (P2:Z.of_nat (PL 5 2)=251176%Z) by (vm_compute;reflexivity).
 assert (P3:Z.of_nat (PL 5 3)=1004712%Z) by (vm_compute;reflexivity).
 assert (N3:N.of_nat (PL 5 3)=1004712%N) by lia.
 assert (N4:N.of_nat (PL 5 3-1)=1004711%N) by lia.
 unfold high_item,labels,long_train. rewrite P2,P3,N3,N4. reflexivity.
Qed.
