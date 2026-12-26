From L3 Require lin3e17_law.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e216_room lin3e37_lean lin3e0_fastphi lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma big_gap k X :
 (3*p4 (upperP k)<=Z.of_N X)%Z -> (L6K k<=X-2)%N.
Proof.
 intro H. rewrite LpF_eq.
 pose proof (lin3e17_law.LpN_Z (PK k)) as L.
 rewrite <-p4_eq in L.
 pose proof (compare_p4 (S (PK k)) (upperP k) ltac:(unfold upperP,Pnx;lia)).
 lia.
Qed.
