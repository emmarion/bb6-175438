From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e252_class lin3e252_amount lin3e252_last lin3e254_affine lin3e254_small lin3e253_start.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition series4 ka v j := forall b, (b<=j)%nat -> allows4 ka (shift4 ka b v).
Lemma seed_series ka r h u rs y j :
 (3<=ka)%nat -> seed4 ka r h u rs y -> (8+5*j+length rs+u<=h)%nat ->
 series4 ka (budget4 ka (last rs 0)) j.
Proof.
 intros K (R & F & A & D & B) L b T.
 rewrite <-budget_shift4 by exact K.
 destruct rs as [|x xs];[contradiction|].
 set (n:=(u-length (x::xs))%nat) in *.
 replace u with (S (length xs)+n)%nat in A by (unfold n;cbn [length] in *;lia).
 apply guard4;[exact K| |].
 - exact (scaled_small4 b ka r h n x xs y K F
    ltac:(cbv zeta;unfold n;cbn [length] in L,D |- *;lia) A).
 - rewrite scaled_origin4. apply Z.divide_mul_r. exact (fourth_digit _ _ _ _ _ _ _ A B).
Qed.
