From L3 Require lin3e115_entry lin3e137_cnt lin3e212_short lin3e213_train lin3e216_room lin3e223_place lin3e233_train lin3e360_open lin3e366_join lin3e366_train lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e212_short lin3e115_entry lin3e216_room lin3e137_cnt lin3e223_place lin3e366_join lin3e366_train lin3e233_train lin3e213_train lin3e360_open lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma before14 m Fb b : i6K (S m+2) b=12 ->
 from_index m Fb 12 = two_more (S m+2) b (from_index m Fb 14).
Proof.
 intro I. unfold from_index,two_more. rewrite I.
 replace (cntA m false-12) with (S (S (cntA m false-14)))
  by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia). reflexivity.
Qed.
Lemma return_room ka y : (p4 (S (depthD ka))<=Z.of_nat y)%Z ->
 (3*p4 (upperP ka)<=Z.of_N (N.of_nat y))%Z.
Proof.
 intro H. pose proof (compare_p4 (upperP ka) (depthD ka)
   ltac:(unfold depthD,sizeD,z3;rewrite upperSize;lia)) as A.
 pose proof (four_pos (upperP ka)). rewrite fourS in H. lia.
Qed.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4.
