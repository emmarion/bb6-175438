From L3 Require lin3e17_law.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e35_kap lin3e20_zone lin3e213_pair lin3e214_end lin3e216_room lin3e92_crossz lin3e83_law lin3e92_inv lin3e16_child lin3e27_law lin3e222_guard lin3e222_child lin3e221_blocks lin3e222_values lin3e223_place lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma sizes_upper ka :
 upperP ka=(sizeM ka+sizeM ka)%nat /\ (childWidth ka+2)%nat=S (sizeM ka).
Proof. unfold upperP,sizeM,Pnx,PEof,childWidth. lia. Qed.
Lemma width_large ka : (3<=ka)%nat -> 100*Z.of_nat (sizeM ka)<=p4 (sizeM ka).
Proof.
 intro K. rewrite p4_eq. apply lin3e38_lvk.p4_lin. unfold sizeM,PEof,PK. lia.
Qed.
Lemma square_lower q a x : 5<=q -> 100*q<=a -> 2*(x+(4*q+8))<=5*a ->
 45*(a*a)<=22*(4*a)^2-120*(q-1+3)*(4*a+1)-127-30*(4*a)*x.
Proof.
 intros Q A X.
 pose proof (Z.mul_le_mono_nonneg_l _ _ (60*a) ltac:(lia) X). nia.
Qed.
Theorem upper_token ka i j w s m :
 (3<=ka)%nat -> childOK ka i j w -> childNumbers ka i j w s m ->
 3*p4 (upperP ka)<=Z.of_N (bigToken s m) /\
 15*(Z.of_N (bigToken s m)-6)=childPsi15 ka i j w+5*childMass3 ka i j w.
Proof.
 intros K (_ & B & _) (S1 & E & M).
 split.
 - rewrite (proj1 (sizes_upper ka)),p4plus.
   rewrite <- (proj2 (width_eq ka)),<-p4_eq in B.
   unfold childTest in B. rewrite <- (proj2 (width_eq ka)) in B.
   change (2*(psiIn ka i j-(Z.of_nat w-4)+(4*Z.of_nat (sizeM ka)+8))<=5*p4 (sizeM ka)) in B.
   assert (Q:5<=Z.of_nat (sizeM ka)) by (unfold sizeM,PEof,PK;lia).
   pose proof (square_lower _ _ _ Q (width_large ka K) B) as T.
   unfold childPsi15,CD in E. fold (childWidth ka) in E.
   unfold FF in E. rewrite (proj2 (sizes_upper ka)),<-p4_eq,fourS in E.
   replace (Z.of_nat (childWidth ka)) with (Z.of_nat (sizeM ka)-1) in E
      by (pose proof (proj1 (width_eq ka));lia).
   unfold psi in E. unfold bigToken. clear - E T. lia.
 - unfold psi in E. unfold bigToken. clear - E M. lia.
Qed.
Definition lowerGap ka i t X :=
 Z.to_nat (Z.of_N X+2-32*Z.of_N (LpN (PK ka))+12*Z.of_nat (PK ka)+4*remT ka i (2+t)).
Theorem lower_room ka i t X :
 (3<=ka)%nat -> enables ka i t -> 3*p4 (upperP ka)<=Z.of_N X ->
 let w:=lowerGap ka i t X in
 (4098<=X)%N /\ 2*p4 (upperP ka)<=Z.of_nat w /\
 3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t).
Proof.
 intros K (V & C) Y w.
 assert (E:expOK i (2+t)) by (unfold expOK,valOK in *;lia).
 destruct (remT_range ka K i (2+t) ltac:(lia) E C) as (T & _).
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) E) as D.
 rewrite (KR_K ka K) in D.
 pose proof (compare_p4 (S (S (S (PK ka)))) (upperP ka) ltac:(unfold upperP,Pnx;lia)) as U.
 rewrite !fourS in U. pose proof (lin3e17_law.LpN_Z (PK ka)) as L.
 rewrite <-p4_eq,fourS in L.
 pose proof (compare_p4 6 (upperP ka) ltac:(unfold upperP,Pnx;lia)) as G.
 change (4096<=p4 (upperP ka)) in G.
 unfold w,lowerGap. lia.
Qed.
