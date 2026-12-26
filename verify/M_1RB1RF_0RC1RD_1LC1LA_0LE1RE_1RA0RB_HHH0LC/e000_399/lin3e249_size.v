From L3 Require lin3e53_e3.
From L3 Require Import lin3e213_train lin3e216_room lin3e245_fire.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e247_train lin3e247_paid lin3e249_guard lin3e249_room lin3e240_guard lin3e248_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lastV := N.to_nat 1022326.
Definition level5child := size5 (fourthSize 5) (span4 1).
Lemma lastV_eq : lin3e53_e3.e3_P=S lastV.
Proof. unfold lastV,lin3e53_e3.e3_P. lia. Qed.
Lemma last_separation q p : 10<=p -> p+5<=q<=2*p -> scales5 q p.
Proof.
 intros P K. split;[unfold scales4;lia|].
 pose proof (compare_p4 (S (S (S (S (S p))))) q ltac:(lia)) as G.
 rewrite !fourS in G. lia.
Qed.
Lemma last_scale : scales5 level5child lastV.
Proof.
 pose proof fifth_size as H. unfold level5child,lastV. apply last_separation;lia.
Qed.
Lemma final_size5 : N.of_nat (final5 (lastV+level5child))=2988589%N.
Proof.
 pose proof fifth_size as H. unfold final5,level5child,lastV. lia.
Qed.
