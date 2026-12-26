From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk.
Import ListNotations.
From L3 Require Import lin3e240_wake lin3e240_count lin3e136_gap lin3e213_train lin3e213_contact lin3e214_end lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition scales4 q p := (10<=p /\ p+3<=q<=2*p)%nat.
Definition within4 q I := 8<=I /\ 2*I<=3*p4 q.
Lemma wake_space q p : scales4 q p ->
 Z.of_nat (wakeCost q)+100<=p4 p /\ 64*p4 p<=p4 q /\
 Z.of_nat (6*Lp p)=8*p4 p-2.
Proof.
 intros (H & D). pose proof (scale_square p H).
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as A. rewrite !fourS in A.
 pose proof (p4_Lp p) as B. rewrite fourS in B.
 split;[|lia].
 unfold wakeCost. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_add,<-mf_Z. unfold mfZ.
 assert (Z.of_nat q<=2*Z.of_nat p) by lia. nia.
Qed.
Theorem wake_guards q p I : scales4 q p -> within4 q I ->
 (1<=p)%nat /\ (1<=q)%nat /\ 8<=I /\
 2*I+Z.of_nat (wakeCost q)+10<=8*p4 q /\
 (wakeCost q<=6*Lp p)%nat /\ Z.of_nat (wakeCost q)<=wakeF q I /\
 p4 q<=2*wakeV q p I /\ wakeV q p I<=4*p4 q.
Proof.
 intros S0a M. destruct (wake_space _ _ S0a) as (A & B & D).
 unfold wakeV,wakeF. destruct S0a as (J & K). unfold within4 in M. lia.
Qed.
Lemma wake_band q D : (10<=q)%nat -> p4 q<=2*D -> 2*D<3*p4 q ->
 within4 q (value q D).
Proof.
 intros Q L U. pose proof (base_range q).
 pose proof (p4_lin q ltac:(lia)) as B. rewrite <-p4_eq in B.
 unfold within4,value. lia.
Qed.
