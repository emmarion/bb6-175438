From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e27_merge lin3e20_asc lin3e9_unit lin3e9_inv lin3e223_place lin3e224_cross lin3e38_fin lin3e34_tr lin3e38_k2 lin3e227_upper lin3e8_arith lin3e38_up lin3e11_inv lin3e229_facts lin3e32_lv2 lin3e17_valb.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition labelsU ka d rs s n Bs :=
 let K:=KR (upperP ka) in
 map Z.of_N (rev Bs)=Z.of_N (bigToken s n)::
 map (fun x=>K+6-3*x) (removelast (newLv K d rs)).
Definition heightU ka x := 128*4^Z.of_nat (upperP ka)*x+PEc (S (upperP ka)) (KR (upperP ka)) true.
Theorem cross_trail ka d rs g gf s n G :
 let st:lst:=(rs,bigSix ka,Some g,Some gf) in let P:=upperP ka in
 let x:=highLast ka d st in let L:=bigSix ka in
 (3<=ka)%nat -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=d ->
 UpPre ka d st -> fits ka d st ->
 exists Bs s1 n1 rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs s1 n1 (L-100) /\
 mergeB (S P) s1 n1 (L-100) (dtsN P)=Some (qHigh ka,rho,m) /\
 labelsU ka d rs s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE (qHigh ka) tE) rho=heightU ka x.
Proof.
 intros st P x L K T E [[V _] F] A.
 pose proof (lvk2_K ka K) as H. fold (upperP ka) in H. fold P in H.
 pose proof H as U.
 destruct H as (HP & _ & _ & LO & _ & _ & D & W & B & D0 & DM & _ & _ & _ & J).
 destruct (cross_core _ _ _ _ _ _ _ _ _ _ U rs d L V F (capSb_ok _ _ _ _ _ A) J)
   as (C & _ & _ & R & X & M & Z0 & _).
 rewrite <- (newLv_eq _ _ eq_refl) in X,M,Z0,R.
 change (rAt (KR P) d (map gz (gapsOf P rs))=x) in X.
 assert (Band:0<=D02K ka+4*last (newLv (KR P) d rs) 0<=4^Z.of_nat P)
   by (clear - LO D0 DM Z0;lia).
 rewrite <-E in C.
 pose proof (merge2_core P HP false (ka+5) (ka+5) (c2K ka) (KR P) (D02K ka)
   eq_refl D W B (gapsOf P rs) s n G T C) as Q.
 cbv zeta in Q. rewrite E,X,R in Q.
 destruct (Q Band M) as (Bs & a & b & rho & m & T1 & T2 & O & Y & Z1).
 exists Bs,a,b,rho,m. exact (conj T1 (conj T2 (conj Z1 (conj O Y)))).
Qed.
