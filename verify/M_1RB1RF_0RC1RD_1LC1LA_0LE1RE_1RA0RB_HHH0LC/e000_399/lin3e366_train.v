From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e38_lvk lin3e51_sweepv lin3e203_ret lin3e216_room lin3e213_train lin3e107_sweep lin3e233_mark lin3e233_train lin3e233_middle lin3e233_word lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition sizeD q p := 3+z3 q p.
Definition chargeD q p := 32*z3 q p+72.
Definition valueD p I := (64*train3 p I+152)%Z.
Theorem crossD q p I : scales3 q p -> lin3e233_middle.middle q I ->
 let z:=sizeD q p in let b:=chargeD q p in
 (Z.of_nat b+12*Z.of_nat z<=valueD p I /\ valueD p I<=p4 (S z) /\
   Z.of_nat b<=power z)%Z /\
 vobjX (firstOdd q I) (OT (dtsN (S (S p))) (N.of_nat b)) =
 Some (KV,[0],z,(valueD p I-Z.of_nat b)%Z).
Proof.
 intros S1 M z b.
 destruct (train3_range _ _ _ S1 M) as (R & L & U).
 assert (J:5<=z3 q p) by (unfold z3;destruct S1;lia).
 pose proof (lin3e38_lvk.p4_lin (z3 q p) J) as T.
 rewrite <-p4_eq in T.
 assert (Y:p4 (S z)=(256*p4 (z3 q p))%Z).
 { unfold z,sizeD. change (p4 (S (S (S (S (z3 q p)))))=(256*p4 (z3 q p))%Z).
   rewrite !fourS. ring. }
 pose proof (compare_p4 (S z) (z+3) ltac:(lia)) as A. rewrite (p4_eq (z+3)) in A.
 split.
 - unfold power,valueD,b,chargeD,z,sizeD in *. lia.
 - cbn [vobjX vobj]. rewrite (sweep3 _ _ _ S1 M).
   unfold firstOdd,vend,lval. rewrite R,nat_N_Z.
   change (hv [0]) with 0%Z. cbn [Nat.even]. change (Z.of_nat 2) with 2%Z.
   unfold b,chargeD. repeat match goal with |- context[(?x <=? ?y)%Z] =>
     rewrite (proj2 (Z.leb_le x y) ltac:(lia)) end. reflexivity.
Qed.
