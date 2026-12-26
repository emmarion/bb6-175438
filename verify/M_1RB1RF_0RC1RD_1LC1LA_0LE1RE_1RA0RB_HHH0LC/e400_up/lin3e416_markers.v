From Coq Require Import Znumtheory Zpow_facts.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_link lin3e41_tow lin3e257_gate lin3e257_exit.
Import ListNotations.
From L3 Require Import lin3e415_equation.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition aligned_end l k r n u :=
 l^Z.of_nat (S n)*vL l k u=muL l^Z.of_nat n*vL l k r.
Lemma add_marker l k r n u :
 aligned_end l k r n u -> aligned_end l k (scG l k r) (S n) (reG l k u).
Proof.
 unfold aligned_end. intro E. rewrite vL_scG,vL_reG.
 rewrite (Nat2Z.inj_succ (S n)),Z.pow_succ_r by lia.
 rewrite (Nat2Z.inj_succ n),!Z.pow_succ_r in * by lia.
 replace (l*(l*l^Z.of_nat n)*(muL l*vL l k u))
   with (l*muL l*(l*l^Z.of_nat n*vL l k u)) by ring. rewrite E. ring.
Qed.
Lemma shift_marker l k r n u :
 aligned_end l k r n u -> aligned_end l k (scG l k r) n (scG l k u).
Proof.
 unfold aligned_end. rewrite !vL_scG. intro E.
 rewrite (Z.mul_comm l (vL _ _ u)),Z.mul_assoc,E. ring.
Qed.
Lemma exit_from_weight l k r n u :
 2<=l -> l^Z.of_nat n*vL l k u=muL l^Z.of_nat n*vL l k r ->
 exitR l k r n=u.
Proof.
 intros L E. unfold exitR. rewrite <-E, Z.mul_comm, Z.div_mul by (apply Z.pow_nonzero;lia).
 apply exact_quotient;[lia|unfold vL;ring].
Qed.
Lemma next_exit l k r n u :
 2<=l -> aligned_end l k r n u -> exitR l k r (S n)=reG l k u.
Proof.
 intros L E. apply exit_from_weight;[exact L|].
 unfold aligned_end in E. rewrite vL_reG.
 rewrite (Nat2Z.inj_succ n) in *. rewrite (Z.pow_succ_r (muL l)) by lia.
 rewrite (Z.mul_comm (muL l) (vL _ _ u)),Z.mul_assoc,E. ring.
Qed.
Lemma previous_exit l k r n u :
 2<=l -> aligned_end l k r n u -> exitR l k r n=scG l k u.
Proof.
 intros L E. apply exit_from_weight;[exact L|].
 unfold aligned_end in E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia.
 rewrite vL_scG,<-E. ring.
Qed.
Lemma marked_exits d r n u :
 let l:=dlam d in let k:=dkap d in let f:=scaleR d in
 2<=l -> aligned_end l k r n u ->
 outR d (f r) (S (S n))=rbG l k u /\
 outR d (f (f r)) (S (S n))=rcG l k u /\
 outR d (f (f (f r))) (S (S (S n)))=rdG l k u /\
 outR d (f (f (f r))) (S (S n))=head_after d u.
Proof.
 intros l k f L A. pose proof (add_marker _ _ _ _ _ A) as B.
 pose proof (shift_marker _ _ _ _ _ B) as C.
 pose proof (add_marker _ _ _ _ _ C) as D.
 exact (conj (next_exit _ _ _ _ _ L B) (conj (next_exit _ _ _ _ _ L C)
   (conj (next_exit _ _ _ _ _ L D) (previous_exit _ _ _ _ _ L D)))).
Qed.
