From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3w_wipe lin3e35_kap lin3e17_any.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e93_sweep lin3e204_room lin3e204_marker.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition far_enough ka y := (64*p4 (S (PbK ka)) <= Z.of_nat y)%Z.
Lemma far_large ka z y : PbK ka+3<=z -> (p4 (S z)<=Z.of_nat y)%Z -> far_enough ka y.
Proof.
 intros L H. unfold far_enough. rewrite p4_eq in *.
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S (S (S (S (PbK ka)))))) (Z.of_nat (S z)) ltac:(lia) ltac:(lia)) as U.
 rewrite p4S,p4S,p4S in U. lia.
Qed.
Definition endI ka i x y := postI (backI (PbK ka) (atV ka i) x) y.
Definition dead ka i x y l u r :=
 lin3w_wipe.CHr l [2;u] [Tp] (restE (S (PbK ka)) (endI ka i x y) r).
