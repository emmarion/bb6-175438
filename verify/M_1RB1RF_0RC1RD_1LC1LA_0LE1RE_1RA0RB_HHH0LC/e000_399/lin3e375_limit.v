From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e216_room lin3e213_train lin3e233_middle lin3e233_word lin3e233_mark lin3e233_train lin3e366_train lin3e107_cfold lin3e239_cells lin3e38_lvk lin3e366_drop lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma mass_limit q p I W h j :
 scales3 q p -> lin3e233_middle.middle q I ->
 Rep (firstOdd q I) W (N.of_nat h) ->
 (h<=3)%nat -> Z.of_nat j<=8192*p4 q ->
 returnD q p I (j+cl K1 [0%nat] W+h)%nat<=120*p4 (sizeD q p).
Proof.
 intros A M Q H J.
 pose proof (object_bound q p I W h 0 A Q) as E.
 destruct (crossD _ _ _ A M) as ((_ & B & _) & _).
 set (z:=sizeD q p) in *. destruct A as (L & T).
 pose proof (lin3e213_train.mass_formula (S (S p))) as F.
 pose proof (compare_p4 (S (S p)) q ltac:(lia)).
 pose proof (compare_p4 (S (S (S (S (S (S q)))))) z ltac:(unfold z,sizeD,z3;lia)) as U0.
 rewrite !fourS in U0.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as U. rewrite <-p4_eq in U.
 unfold returnD. fold z. rewrite fourS in B |- *.
 cbn [clS firstOdd] in E. lia.
Qed.
