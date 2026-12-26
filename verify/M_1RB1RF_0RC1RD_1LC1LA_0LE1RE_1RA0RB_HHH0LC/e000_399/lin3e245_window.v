From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e28_cert.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition residue3 ka :=
 Z.to_N ((-15*Z.of_nat (front3 ka)-26-5*c3h ka) mod mZ (ka+7)).
Definition lifts3 ka k :=
 forall a, (a<4)%N ->
 winC (even4 ka) (ka+7) (ka+8) k (residue3 ka+a*4^N.of_nat (S (ka+7)))=true.
Lemma front_lifts : lifts3 5 3.
Proof.
 intros a H. assert (A:(a=0 \/ a=1 \/ a=2 \/ a=3)%N) by lia.
 destruct A as [E | [E | [E | E]]];subst a;vm_compute;reflexivity.
Qed.
