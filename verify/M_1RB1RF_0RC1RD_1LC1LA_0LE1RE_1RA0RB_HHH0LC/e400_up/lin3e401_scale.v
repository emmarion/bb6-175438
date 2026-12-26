From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e214_end lin3e213_train lin3e401_first lin3e216_room lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition far_scale z p :=
 10<=p /\ z<=3*p /\ p+6<=z.
Theorem enough_train q e I b p :
 let x:=e-2 in let z:=sizeD q x in
 scales3 q x -> lin3e233_middle.middle q I ->
 far_scale z p -> (Z.of_nat b<=p4 (z3 q x))%Z ->
 enoughV z p (valueD x I-Z.of_nat b).
Proof.
 intros x z Scale M (P & U & L) B.
 pose proof (train3_range _ _ _ Scale M) as (_ & Low & High).
 pose proof (scale_square p P) as Price.
 assert (Y:p4 (S z)=(256*p4 (z3 q x))%Z).
 { unfold z,sizeD. change (p4 (S (S (S (S (z3 q x)))))=(256*p4 (z3 q x))%Z).
   rewrite !fourS. ring. }
 assert (W:S (S (S p))<=z3 q x) by (unfold z,sizeD in L;lia).
 pose proof (compare_p4 _ _ W) as D. rewrite !fourS in D.
 unfold enoughV. split.
 - unfold mqZ. nia.
 - rewrite Y. unfold valueD. rewrite !fourS. nia.
Qed.
