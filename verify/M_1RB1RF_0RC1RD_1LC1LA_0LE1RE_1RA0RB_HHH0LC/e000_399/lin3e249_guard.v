From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e240_wake lin3e240_count lin3e240_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition scales5 q p := scales4 q p /\ 1024*p4 p<=p4 q.
Definition within5 q I := p4 q<=3*I /\ 16*I<=31*p4 q.
Theorem wake5_guards q p I : scales5 q p -> within5 q I ->
 (1<=p)%nat /\ (1<=q)%nat /\ 8<=I /\
 2*I+Z.of_nat (wakeCost q)+10<=8*p4 q /\
 (wakeCost q<=6*Lp p)%nat /\ Z.of_nat (wakeCost q)<=wakeF q I /\
 p4 q<=16*wakeV q p I /\ 3*wakeV q p I<=10*p4 q.
Proof.
 intros (S0a & L) M. destruct (wake_space _ _ S0a) as (A & B & D).
 unfold wakeV,wakeF. destruct S0a as (J & K). unfold within5 in M. lia.
Qed.
