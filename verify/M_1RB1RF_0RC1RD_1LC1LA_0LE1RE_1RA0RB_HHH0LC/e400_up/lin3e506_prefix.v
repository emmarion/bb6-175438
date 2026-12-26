From L3 Require lin3e223_place lin3e38_fin lin3e502_date lin3e503_direct lin3e503_land lin3e504_ok lin3e505_survive lin3e506_pre.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e503_land lin3e503_direct lin3e223_place lin3e38_fin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e504_ok lin3e502_date.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e505_survive.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e506_pre.
Local Open Scope nat_scope.
Definition lowerChecks ka := forall Q, Q<first_date ka -> lowGate ka Q.
Definition paymentChecks ka :=
 let T:=first_date ka in
 forall d, d<T ->
 (forall Q, d<=Q<=2*d+1 -> full_land (upperP ka) (Z.to_N (atAge ka Q d))) /\
 merge_test (upperP ka) (D02K ka) (atAge ka (2*d+1) d).
Theorem payments_iff ka :
 paymentChecks ka <-> forall Q, Q<clean ka -> oldTests ka Q.
Proof.
 unfold paymentChecks,clean. split.
 - intros A Q H d D B. destruct (A d D) as (P & M).
   split;[exact (P Q B)|intros ->;exact M].
 - intros A d H. split.
   + intros Q W. exact (proj1 (A Q ltac:(lia) d H W)).
   + exact (proj2 (A (2*d+1) ltac:(lia) d H ltac:(lia)) eq_refl).
Qed.
