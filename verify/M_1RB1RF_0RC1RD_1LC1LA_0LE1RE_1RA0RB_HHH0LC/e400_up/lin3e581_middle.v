From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e581_low.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma companion_bound a d x v r :
 companion a d -> 0<x -> 88<v ->
 9*x-(40*a-9*d)=r*v -> v<=9*x+88.
Proof.
 intros W X B E. destruct W as [[-> ->]|[[-> ->]|[-> ->]]];
 destruct (Z.lt_trichotomy r 0) as [L|[L|L]];nia.
Qed.
Local Opaque target powZ mZ.
Lemma medium_clear ka i a d j :
 (3<=ka)%nat -> companion a d -> (56<j<=4*i+20)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (k:=Nat.min i j). assert (P:(8<=k /\ k<=i /\ k<=j /\ j<=4*k+20)%nat)
   by (unfold k;lia).
 destruct (two_divides ka i k K ltac:(lia)) as [s E].
 destruct (mod_two k j ltac:(lia)) as [r R].
 pose proof (middle_bound k ltac:(lia)) as M.
 assert (V:powZ 2 (k+3)<=9*(n*mZ j-(a*target ka i+d))+88).
 { apply (companion_bound a d _ _ (9*n*r-a*s) W);[lia|lia|].
   rewrite R. replace ((9*n*r-a*s)*powZ 2 (k+3)) with
     (9*n*(r*powZ 2 (k+3))-a*(s*powZ 2 (k+3))) by ring.
   rewrite <-E. ring. }
 lia.
Qed.
