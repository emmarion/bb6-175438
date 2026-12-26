From L3 Require lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3e9_unit lin3e16_turn lin3e17_val lin3e17_valb lin3e27_merge lin3e28_free.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e503_train lin3e503_merge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition merge_test P D0 r := train_number P (S P) true (2*4^Z.of_nat (S P)-(D0+4*r)).
Theorem paid_test P s n G K r D0 :
 let q:=S P in
 (4<=P)%nat -> (s<=2*LpN q)%N -> (6<=G)%N ->
 D0=2*4^Z.of_nat (S P)-(K+Cw q true)+Z.of_N (6*LpN P-6) ->
 Z.of_N (bOf q s)+(6*Z.of_N (LpN P)-4-Z.of_N G)=K-4*r ->
 psi (FO q tE) (LpN q+1)-psi (FO q tE) 0+Z.of_nat (lin3s3_fdesc.usedEndF q t1)+
 Z.of_nat (cQ q)<Z.of_N (bOf q s) ->
 ((exists pe u x,mergeB q s n G (dtsN P)=Some (pe,u,x)) <-> merge_test P D0 r).
Proof.
 intros q H S0' A D B C.
 pose proof (bOf_psi q s S0') as E.
 destruct (rho_range q s S0' ltac:(clear - C E;lia)) as (H0 & I & J).
 unfold q. rewrite (merge_exact P s n G H).
 unfold full_merge,merge_test. cbv zeta. fold q. rewrite H0.
 replace (Z.of_N (bOf q s)+Cw q true-Z.of_N (G-2))
   with (2*4^Z.of_nat (S P)-(D0+4*r)) by (pose proof (LpN_pos P) as B0;clear - A B D B0;lia).
 split;[tauto|intro T;exact (conj (conj I J) (conj A T))].
Qed.
