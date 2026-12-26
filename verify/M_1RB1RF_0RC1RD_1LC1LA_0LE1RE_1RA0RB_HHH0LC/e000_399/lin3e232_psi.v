From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e20_zone lin3e16_child lin3e27_law lin3e38_sz lin3e223_place lin3e224_cross lin3e229_hit lin3e230_cross lin3e230_fire lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma psi_lower P a :
 (3<=P)%nat ->
 2*(a+(4*Z.of_nat (2*S P+2)+8))<=5*p4 (2*S P+2) ->
 15*p4 (S (Pnx P))<=2*(CD P-30*FF (2*P+3)*a).
Proof.
 intros H B. unfold CD,FF.
 rewrite !p4_eq in *.
 set (q:=(2*S P+2)%nat) in *.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ,Nat2Z.inj_add,!Z.pow_succ_r,Z.pow_add_r by lia.
 pose proof (lin3e38_lvk.p4_lin q ltac:(unfold q;lia)).
 assert (Z.of_nat (2*P+3)+1=Z.of_nat q) by (unfold q;lia).
 assert (Q:5<=Z.of_nat q) by (unfold q;lia).
 set (x:=4^Z.of_nat q) in *.
 assert (L:2*a<=5*x) by lia.
 pose proof (Z.mul_le_mono_nonneg_l _ _ x ltac:(lia) L).
 nia.
Qed.
Lemma fired_large ka x g rho m s inc :
 (3<=ka)%nat -> fired ka x g rho m s inc ->
 2*hitValue (upperP ka) x (Z.of_N g)<=5*4^Z.of_nat (qHigh ka) ->
 p4 (third ka)<=2*psi (FO (third ka) tE) s.
Proof.
 intros K (_ & _ & E & _) B.
 pose proof (regP2 ka K) as (H & _). fold (upperP ka) in H.
 pose proof (psi_lower (upperP ka) (heightU ka x-(Z.of_N g-4)) ltac:(lia)
    ltac:(rewrite p4_eq;exact B)) as L.
 rewrite <-E in L. fold (third ka) in L. lia.
Qed.
