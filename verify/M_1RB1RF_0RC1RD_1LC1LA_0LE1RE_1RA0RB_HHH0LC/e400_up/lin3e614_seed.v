From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e42_fast lin3e227_upper lin3e525_tick lin3e41_tow lin3e261_birth lin3e34_tr lin3e41_cyc lin3e537_cross lin3e572_start lin3e582_flow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition merged P x u :=
 [lvOf P (mgS P x [] (Z.to_N (u-tollL P)))].
Lemma paid_child d u :
 seedRoom d u -> readyGap d (seedRow d u).
Proof.
 intros [_ H]. split;[reflexivity|].
 change ((4100<=Z.to_N (u-tollL (dP d)))%N /\
   (MRof (dP d) (dM d)+4<=Z.of_N (Z.to_N (u-tollL (dP d))))%Z).
 lia.
Qed.
Lemma birth d u a p :
 RegA (dP d) -> seedRoom d u ->
 routeAt (dP d) u a p [] a p (singleton (dP d) u).
Proof.
 intros R [L H]. apply ascendAt. refine (rise_sound _ _ _ _ _). apply RiseTop;[pose proof (proj1 (proj1 R));lia|lia|lia].
Qed.
Theorem paid_merge d u x a p :
 seedRoom d u -> loneAdmission d x ->
 routeAt (dP d) x a p (singleton (dP d) u) a p (merged (dP d) x u).
Proof.
 intros U (B & X). apply ascendAt. refine (rise_sound _ _ _ _ _).
 exact (RiseMerge d x [] (Z.to_N (u-tollL (dP d))) [] B (paid_child d u U) X).
Qed.
