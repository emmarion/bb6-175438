From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition span_test w :=
 forall (P:nat->Prop), (forall i,{P i}+{~P i}) ->
 forall a b, a<=b -> b<=a+w -> P a ->
 (forall i,a<=i<=b -> P i) \/
 exists q, a<=q<b /\ (forall i,a<=i<=q -> P i) /\ ~P (S q).
Lemma test_one : span_test 1.
Proof.
 intros P D a b L U H. destruct (D b) as [T|T].
 - left. intros i I0. assert (i=a \/ i=b) by lia. destruct H0 as [->| ->];assumption.
 - right. exists a. assert (b=S a) by (destruct (Nat.eq_dec b a);[subst;contradiction|lia]).
   subst b. split;[lia|]. split;[intros i I0;replace i with a by lia;exact H|exact T].
Qed.
Theorem test_twice w : span_test w -> span_test (w+w).
Proof.
 intros Half P D a b L U H.
 destruct (le_dec b (a+w)) as [B|B];[exact (Half P D a b L B H)|].
 destruct (Half P D a (a+w) ltac:(lia) (le_n _) H) as [Left|[q [I0 [Good Bad]]]].
 - destruct (Half P D (a+w) b ltac:(lia) ltac:(lia) (Left (a+w) ltac:(lia)))
     as [Right|[q [J [Good Bad]]]].
   + left. intros i X. destruct (le_dec i (a+w));[apply Left|apply Right];lia.
   + right. exists q. split;[lia|]. split;[|exact Bad].
     intros i X. destruct (le_dec i (a+w));[apply Left|apply Good];lia.
 - right. exists q. split;[lia|exact (conj Good Bad)].
Qed.
