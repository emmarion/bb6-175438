From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e223_place lin3e236_deposit lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e238_cross lin3e40_lvg lin3e38_lvl lin3e244_cap lin3e245_last lin3e40_cross lin3e15_inst lin3e15_ucls.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition labels3 ka d rs s n Bs :=
 let K:=KR (front3 ka) in
 map Z.of_N (rev Bs)=Z.of_N (bigToken s n)::
 map (fun x=>K+6-3*x) (removelast (newLv K d rs)).
Definition height3 ka x := 128*4^Z.of_nat (front3 ka)*x+PEc (S (front3 ka)) (KR (front3 ka)) true.
Theorem front_trail ka d rs g gf s n G :
 let st:lst:=(rs,topSix ka,Some g,Some gf) in let P:=front3 ka in
 let x:=frontLast ka d st in let L:=topSix ka in
 (3<=ka)%nat -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=d ->
 aligned3 ka d st -> fits3 ka d st ->
 exists Bs s1 n1 rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs s1 n1 (L-ue (ucz3 lin3k_phi.pA)) /\
 mergeB (S P) s1 n1 (L-ue (ucz3 lin3k_phi.pA)) (dtsN P)=Some (even4 ka,rho,m) /\
 labels3 ka d rs s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE (even4 ka) tE) rho=height3 ka x.
Proof.
 intros st P x L K T E [[V _] F] A.
 pose proof (lvg3_K ka K) as H. change (PL ka 2) with (front3 ka) in H. fold P in H.
 pose proof H as U.
 destruct H as (HP & _ & (Hok & Hr & He) & LO & _ & _ & D & W & B & D0 & DM & _ & _ & _ & J).
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ U rs d L V F A J)
   as (C & _ & _ & R & X & M & Z0 & _).
 rewrite <- (newLv_eq _ _ eq_refl) in X,M,Z0,R.
 change (rAt (KR P) d (map gz (gapsOf P rs))=x) in X.
 assert (Band:0<=D03K ka+4*last (newLv (KR P) d rs) 0<=4^Z.of_nat P)
   by (clear - LO D0 DM Z0;lia).
 change (last (newLv (KR P) d rs) 0 mod 4^Z.of_nat (S (ka+7))=c3h ka) in M.
 rewrite <-E in C.
 pose proof (mergeU_core (ucz3 lin3k_phi.pA) Hok Hr He P HP false (ka+7) (ka+7) (c3h ka) (KR P) (D03K ka)
   eq_refl D W B (gapsOf P rs) s n G T C) as Q.
 cbv zeta in Q. rewrite E,X,R in Q.
 destruct (Q Band M) as (Bs & a & b & rho & m & T1 & T2 & O & Y & Z1).
 exists Bs,a,b,rho,m. exact (conj T1 (conj T2 (conj Z1 (conj O Y)))).
Qed.
