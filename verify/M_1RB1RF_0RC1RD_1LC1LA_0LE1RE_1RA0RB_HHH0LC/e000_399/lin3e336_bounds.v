From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e322_limits lin3e324_norm lin3e227_upper lin3e324_price lin3e324_cost.
From Coq Require Import List.
Import ListNotations.
From L3 Require Import lin3e38_sz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma price_bounds l k x t :
 10000<=l -> 0<x -> 0<=k -> 2*k<=l*x -> 10*x<=t -> 3*t<=32*x ->
 4000*l*x<=1000*vL l k (5*x) /\
 1000*vL l k (t+4*x)<=15200*l*x /\
 16000*l*x<=1000*vL l k (17*x) /\ 17*x<t+8*x.
Proof. intros. unfold vL. repeat split; nia. Qed.
Lemma price_room P l k : RegSz P -> 10000<=l -> 0<=k ->
 let x:=4^Z.of_nat P in let t:=tollL P in
 2*k<=l*x ->
 4000*l*x<=1000*vL l k (5*x) /\
 1000*vL l k (t+4*x)<=15200*l*x /\
 16000*l*x<=1000*vL l k (17*x) /\ 17*x<t+8*x.
Proof.
 intros R L K x t H. apply price_bounds; try assumption.
 all: pose proof (proj1 R); pose proof (p4_large P ltac:(lia)); pose proof (L_A P R);
   unfold x,t,tollL;rewrite ?(UK_R P R);lia.
Qed.
Local Open Scope bool_scope.
Definition tight i :=
 let j:=lineR i in
 Z.leb (costR (Nat.pred j)*lam2^Z.of_nat i*(1005*rc)) (rs*1*capR (Nat.pred j) 4000) &&
 Z.leb (rs*1*capR j 15200) (costR j*lam2^Z.of_nat i*(995*rc)) &&
 Z.leb (costR j*lam2^Z.of_nat i*(1005*rc)) (rs*1*capR j 16000).
Lemma six_tight : forallb tight (seq 0 6)=true.
Proof. vm_compute. reflexivity. Qed.
