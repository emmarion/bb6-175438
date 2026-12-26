From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3e16_child lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvk lin3e223_place lin3e230_fire lin3e216_room lin3e229_hit.
Import ListNotations.
From L3 Require Import lin3e239_price lin3e239_cells lin3e190_merge lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fired_mass ka x g rho m s inc G :
 let q:=third ka in
 (3<=ka)%nat -> 4*x<=4^Z.of_nat (upperP ka) ->
 0<=hitValue (upperP ka) x (Z.of_N g) -> fired ka x g rho m s inc ->
 Z.of_N G<=p4 q ->
 Z.of_nat (mass (FO q t1) s (N.to_nat (inc+m)) (N.to_nat G))<=8192*p4 q.
Proof.
 intros q K X H F D.
 pose proof (high_price ka x g rho m s inc K X H F) as A.
 destruct F as (_ & _ & _ & B). fold q in B.
 set (P:=upperP ka) in *. set (c:=(2*P+3)%nat) in *.
 pose proof (even_cells (S c) rho) as L.
 assert (T:(P+P<=q /\ c+2<=q /\ 5<=q)%nat) by (unfold q,third,Pnx,c,P;lia).
 pose proof (compare_p4 (P+P) q ltac:(lia)).
 pose proof (compare_p4 (c+2) q ltac:(lia)) as U. rewrite p4_eq in U at 1. fold (FF c) in U.
 pose proof (p4_lin q ltac:(lia)) as M. rewrite <-p4_eq in M.
 unfold mass. rewrite !Nat2Z.inj_add,odd_cells. lia.
Qed.
