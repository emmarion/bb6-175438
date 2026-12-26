From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e233_middle lin3e233_word lin3e233_mark lin3e233_train lin3e107_sweep lin3e51_sweepv lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition after3 q p I b : sst :=
 (KE,[],(3+z3 q p)%nat,-32*train3 p I-48+128*p4 (z3 q p)-Z.of_nat b).
Theorem end3 q p I b : scales3 q p -> middle q I -> p4 p<=Z.of_nat b ->
 vobjX (firstOdd q I) (OA (dtsN (S (S p))) (N.of_nat b))=Some (after3 q p I b).
Proof.
 intros H M F.
 change (match vtrain (firstOdd q I) (dtsN (S (S p))) with
   | Some v=>vend v true (N.of_nat b) | None=>None end=Some (after3 q p I b)).
 rewrite (sweep3 q p I H M).
 destruct (train3_range q p I H M) as (R & A & B).
 destruct (end3_price _ _ H) as (E & D).
 set (z:=z3 q p) in *. set (J:=train3 p I) in *.
 set (L:=lval [0%nat] z J).
 assert (W:L=J+2) by (unfold L,lval;rewrite R;change (hv [0%nat]) with 0;lia).
 assert (X:0<=mdZ (Z.of_nat z)) by (unfold mdZ;nia).
 unfold firstOdd,vend,after3. cbv zeta. fold z J L. rewrite R.
 cbn [Nat.even]. change (Z.of_nat 0) with 0. change (Z.of_nat 2) with 2.
 replace (Z.of_N (N.of_nat b)) with (Z.of_nat b) by lia.
 repeat match goal with |- context [ (?a <=? ?b)%Z ] =>
   rewrite (proj2 (Z.leb_le a b) ltac:(lia)) end. reflexivity.
Qed.
