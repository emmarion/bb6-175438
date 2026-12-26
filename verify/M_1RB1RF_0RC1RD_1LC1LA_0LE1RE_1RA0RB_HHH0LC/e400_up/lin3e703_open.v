From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e94_reg lin3e37_lean lin3e92_inv lin3e220_merge lin3e222_guard lin3e222_child lin3e221_blocks lin3e221_full lin3e222_values lin3e222_pair lin3e223_cycle lin3e32_scal lin3e224_balance lin3e703_bound.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition baseGates ka i t :=
 mergeOK ka i t /\ mergeOK ka (i+2) (S t) /\ enables ka (i+4) (S t).
Definition carryGates ka i t :=
 baseGates ka i t /\ childOK ka (i+6) (S (S (2+t))) (produced ka i t).
Lemma ordinary_gates ka i t : 3<=ka -> gates ka i t -> carryGates ka i t.
Proof.
 intros K (A & B & C & D). exact (conj (conj A (conj B C)) (next_test _ _ _ K A B C D)).
Qed.
Lemma extended_gates ka i t :
 3<=ka -> baseGates ka i t ->
 (12*Z.of_nat (PK ka)+16+4*remT ka (i+6) (2+S (S t))<=20*4^Z.of_nat (PK ka))%Z ->
 carryGates ka i t.
Proof.
 intros K A D. split;[exact A|].
 destruct A as (((_ & C) & V & _) & (M & _) & H).
 exact (extended_test ka i (2+t) _ K ltac:(lia) V C D (computed_gap ka i t K M H)).
Qed.
Local Open Scope Z_scope.
Lemma base_rem ka i t : (3<=ka)%nat -> baseGates ka i t ->
 let j:=(2+t)%nat in let x:=remT ka i j in
 remT ka (i+2) (S j)=fullR ka x /\ remT ka (i+4) (S j)=placeR ka x /\
 remT ka (i+6) (S (S j))=childR ka x.
Proof.
 intros K ((_ & H & _) & _) j x.
 assert (E:expOK i j) by (unfold j,expOK,valOKh in *;lia).
 assert (A:remT ka (i+2) (S j)=fullR ka x).
 { unfold fullR,x. rewrite <- reOf_val. symmetry. apply (remT_re ka K);[unfold j;lia|exact E]. }
 assert (B:remT ka (i+4) (S j)=placeR ka x).
 { replace (i+4)%nat with (i+2+2)%nat by lia.
   rewrite <- (remT_f ka K) by (unfold j,expOK in *;lia).
   rewrite A. unfold placeR. reflexivity. }
 split;[exact A|]. split;[exact B|].
 replace (i+6)%nat with (i+4+2)%nat by lia.
 rewrite <- (remT_re ka K) by (unfold j,expOK in *;lia).
 rewrite B,reOf_val. unfold childR. reflexivity.
Qed.
Lemma base_child ka i t :
 (3<=ka)%nat -> baseGates ka i t ->
 let j:=(2+t)%nat in let x:=remT ka i j in let w:=produced ka i t in
 childPsi15 ka (i+6) (S (S j)) w=outputPsi ka x /\
 childMass3 ka (i+6) (S (S j)) w=outputMass ka x.
Proof.
 intros K H j x w. destruct (base_rem _ _ _ K H) as (B & C & D).
 destruct H as (_ & (T & _) & U).
 pose proof (computed_gap _ _ _ K T U) as W. unfold cycleGap in W.
 fold j w x in W,B,C,D. rewrite B,C in W.
 unfold childPsi15,childMass3,psiIn,gainM. rewrite W,D.
 split;[reflexivity|]. unfold outputMass,deltaIn,childWidth. rewrite (Z.sub_sub_distr _ (AvK ka*childR ka x+PEK ka)). reflexivity.
Qed.
