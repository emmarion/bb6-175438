From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e237_value lin3e27_law lin3e16_child.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fourth_power n : exists a, 4^(2*Z.of_nat n)=15*a+1.
Proof.
 induction n as [|n [a E]].
 - exists 0. reflexivity.
 - exists (16*a+1). rewrite Nat2Z.inj_succ.
   replace (2*Z.succ (Z.of_nat n)) with (2*Z.of_nat n+2) by lia.
   rewrite Z.pow_add_r,E by lia. ring.
Qed.
Lemma ff_residue P : exists a, FF (pc3 P)=15*a+4.
Proof.
 destruct (fourth_power (P+2)%nat) as [a E]. exists (4*a).
 unfold FF,pc3. replace (Z.of_nat (2*P+3+2)) with (2*Z.of_nat (P+2)+1) by lia.
 rewrite Z.pow_add_r,E by lia. ring.
Qed.
Lemma divisors P : exists b c,
 CD P=15*b /\ 5*(2*FF (pc3 P)+12*Z.of_nat (pc3 P)+55)=15*c.
Proof.
 destruct (ff_residue P) as [a H].
 unfold CD. change (2*P+3)%nat with (pc3 P). rewrite H.
 exists (330*a*a+176*a+15-8*(Z.of_nat (pc3 P)+3)*(15*a+5)).
 exists (10*a+4*Z.of_nat (pc3 P)+21). split;ring.
Qed.
Definition bill P x g := price3 P x g-15*phi3 P 0+15*final3 P.
Definition token P x g := 6+yield3 P x g/15.
Theorem exact_fees P x g :
 15*(token P x g-6)=yield3 P x g /\ 15*(bill P x g/15)=bill P x g.
Proof.
 destruct (divisors P) as (b & c & H & G).
 unfold token,bill,yield3,price3. rewrite H,G.
 replace (30*FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4)))
    with (30*(FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4)))) by ring.
 clear H G. generalize (FF (pc3 P)*(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-(Z.of_N g-4))),
    ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true-3-
     (128*4^Z.of_nat P*x+PEc (S P) (KR P) true)+(Z.of_N g-4)),(phi3 P 0),(final3 P).
 intros. split;lia.
Qed.
