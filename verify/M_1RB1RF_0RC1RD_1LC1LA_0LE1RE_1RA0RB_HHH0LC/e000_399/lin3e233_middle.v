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
From L3 Require Import lin3e38_lvk lin3e213_train lin3e20_zone lin3e16_child lin3e27_law lin3e38_sz lin3e223_place lin3e224_cross lin3e229_hit lin3e230_cost lin3e230_cross lin3e230_fire lin3e232_high lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma high_ceiling P a :
 0<=a+(4*Z.of_nat (2*S P+2)+8) ->
 CD P-30*FF (2*P+3)*a<=88*p4 (S (Pnx P)).
Proof.
 intros B. unfold CD,FF. rewrite p4_eq.
 set (q:=(2*S P+2)%nat) in *.
 replace (2*P+3+2)%nat with (S q) by (unfold q;lia).
 replace (S (Pnx P)) with (S (q+q)) by (unfold q,Pnx;lia).
 rewrite !Nat2Z.inj_succ, (Nat2Z.inj_add q q),!Z.pow_succ_r,Z.pow_add_r by lia.
 assert (Z.of_nat (2*P+3)+1=Z.of_nat q) by (unfold q;lia).
 pose proof (Z.pow_nonneg 4 (Z.of_nat q) ltac:(lia)).
 set (x:=4^Z.of_nat q) in *.
 pose proof (Z.mul_nonneg_nonneg _ _ H0 B). nia.
Qed.
Definition atOdd q s G := psi (FO q tE) s-Z.of_N G-p4 (S q)+4*Z.of_nat q+9.
Definition middle q I := p4 q<=2*I /\ I<=2*p4 q.
Theorem fired_middle ka x g rho m s inc gf :
 let P:=upperP ka in let q:=third ka in
 (3<=ka)%nat -> fired ka x g rho m s inc ->
 0<=hitValue P x (Z.of_N g) -> 4*hitValue P x (Z.of_N g)<=p4 (qHigh ka) ->
 0<=thirdGap P gf -> 2*thirdGap P gf<p4 q ->
 middle q (atOdd q s (Z.to_N (thirdGap P gf))).
Proof.
 intros P q K (_ & _ & E & _) A B D F.
 pose proof (proj1 (regP2 _ K)) as R. fold (upperP ka) in R. fold P in R.
 pose proof (high_region P (heightU ka x-(Z.of_N g-4)) ltac:(lia) B) as T.
 pose proof (high_ceiling P (heightU ka x-(Z.of_N g-4)) A) as U.
 fold P q in E. rewrite <- E in T,U. unfold P in T,U. fold (third ka) in T,U. fold q in T,U.
 assert (Q:(5<=q)%nat) by (unfold q,third,Pnx;fold P;lia).
 pose proof (lin3e38_lvk.p4_lin q Q) as V. rewrite <-p4_eq in V.
 unfold middle,atOdd. rewrite Z2N.id by exact D. rewrite fourS. clear - T U F Q V D. lia.
Qed.
