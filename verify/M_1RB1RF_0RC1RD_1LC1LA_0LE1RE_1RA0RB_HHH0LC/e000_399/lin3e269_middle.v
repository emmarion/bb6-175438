From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e35_hcr.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law lin3e269_low.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition powZ (b:Z) (n:nat) := b^Z.of_nat n.
Lemma powZ_S b i : powZ b (S i)=b*powZ b i.
Proof. unfold powZ. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma powZ_plus b i j : powZ b (i+j)=powZ b i*powZ b j.
Proof. unfold powZ. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Theorem target_value ka i : (3<=ka)%nat ->
 9*target ka i+40=powZ 10 i*(19200*powZ 4 ka+3880).
Proof.
 intro K. induction i as [|i E].
 - change (powZ 10 0) with 1. unfold powZ. rewrite lK_Z by lia. cbn [target]. ring.
 - rewrite powZ_S. cbn [target]. lia.
Qed.
Lemma two_divides ka i k : (3<=ka)%nat -> (k<=i)%nat ->
 exists r, 9*target ka i+40=r*powZ 2 (k+3).
Proof.
 intros K L. rewrite target_value by exact K.
 assert (B:powZ 10 i=powZ 2 k*(powZ 5 k*powZ 10 (i-k))).
 { replace (powZ 10 i) with (powZ 10 (k+(i-k))) by (f_equal;lia).
   rewrite powZ_plus. unfold powZ. change 10 with (2*5) at 1.
   rewrite Z.pow_mul_l. ring. }
 exists (powZ 5 k*powZ 10 (i-k)*(2400*powZ 4 ka+485)).
 rewrite B,powZ_plus. change (powZ 2 3) with 8. ring.
Qed.
Lemma mod_two k j : (1<=k<=j)%nat ->
 exists r, mZ j=r*powZ 2 (k+3).
Proof.
 intro K. exists (powZ 2 (2*S j-(k+3))).
 rewrite <-powZ_plus. replace (2*S j-(k+3)+(k+3))%nat with (2*S j)%nat by lia.
 unfold mZ,powZ. rewrite Nat2Z.inj_mul,Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma middle_bound k : (8<=k)%nat ->
 9*(16*Z.of_nat k+84)+88<=powZ 2 (k+3).
Proof.
 intro K. induction K as [|k K IH].
 - change (powZ 2 (8+3)) with 2048. lia.
 - change (powZ 2 (S k+3)) with (powZ 2 (S (k+3))). rewrite powZ_S. lia.
Qed.
Lemma diff_large a d x v r :
 shape a d -> 0<x -> 88<v ->
 9*x-(40*a-9*d)=r*v -> v<=9*x+88.
Proof.
 intros W X B E. destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
 destruct (Z.lt_trichotomy r 0) as [L|[L|L]];nia.
Qed.
Local Opaque target powZ mZ.
Lemma middle_clear ka i a d j :
 (3<=ka)%nat -> shape a d -> (56<j<=4*i+20)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros K W [L U] n H.
 set (k:=Nat.min i j). assert (P:(8<=k /\ k<=i /\ k<=j /\ j<=4*k+20)%nat)
   by (unfold k;lia).
 destruct (two_divides ka i k K ltac:(lia)) as [s E].
 destruct (mod_two k j ltac:(lia)) as [r R].
 pose proof (middle_bound k ltac:(lia)) as M.
 assert (V:powZ 2 (k+3)<=9*(n*mZ j-(a*target ka i+d))+88).
 { apply (diff_large a d _ _ (9*n*r-a*s) W);[lia|lia|].
   rewrite R. replace ((9*n*r-a*s)*powZ 2 (k+3)) with
     (9*n*(r*powZ 2 (k+3))-a*(s*powZ 2 (k+3))) by ring.
   rewrite <-E. ring. }
 lia.
Qed.
