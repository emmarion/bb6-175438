From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e236_deposit lin3e238_cross lin3e213_train lin3e42_fast.
Import ListNotations.
From L3 Require Import lin3e230_cost lin3e245_cross lin3e245_fire lin3e38_lvl lin3e229_hit lin3e232_high lin3e233_middle lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem child_middle ka x g rho m s inc gf :
 let P:=front3 ka in let q:=fourthSize ka in
 (3<=ka)%nat -> fired4 ka x g rho m s inc ->
 0<=hitValue P x (Z.of_N g) -> 4*hitValue P x (Z.of_N g)<=p4 (even4 ka) ->
 0<=thirdGap P gf -> 2*thirdGap P gf<p4 q ->
 middle q (atOdd q s (Z.to_N (thirdGap P gf))) /\ Z.of_N (Z.to_N (thirdGap P gf))<psi (FO q tE) s.
Proof.
 intros P q K (_ & _ & E & _) A B D F.
 pose proof (proj1 (proj1 (regA_PL ka 2 K))) as R. change (PL ka 2) with (front3 ka) in R. fold P in R.
 pose proof (high_region P (height3 ka x-(Z.of_N g-4)) ltac:(lia) B) as T.
 pose proof (high_ceiling P (height3 ka x-(Z.of_N g-4)) A) as U.
 fold P q in E. rewrite <- E in T,U. unfold P in T,U. fold (fourthSize ka) in T,U. fold q in T,U.
 assert (Q:(5<=q)%nat) by (unfold q,fourthSize,Pnx;fold P;lia).
 pose proof (lin3e38_lvk.p4_lin q Q) as V. rewrite <-p4_eq in V.
 unfold middle,atOdd. rewrite Z2N.id by exact D. rewrite fourS. clear - T U F Q V D. lia.
Qed.
