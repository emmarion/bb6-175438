From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e17_any.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e213_contact lin3e213_train lin3e35_kap lin3e20_zone lin3e201_apply lin3e218_return lin3e219_path lin3e221_loop lin3e223_place lin3e224_cross lin3e197_dash lin3e225_path lin3e226_train lin3e226_descent lin3e226_space lin3e233_pass lin3e233_train lin3e230_fire lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition even3 n := 3+z3 (third (level n)) (span3 n).
Lemma later_scale n :
 exitSize n<=even3 n /\ even3 n<=6*depth n+19.
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _).
 unfold lin3e197_dash.wide in E.
 unfold even3,z3,span3,exitSize,trainExit,third,qHigh,childP.
 rewrite depth_formula. unfold upperP,Pnx,PK,level. lia.
Qed.
Lemma cheap_exit n D W :
 let q:=qHigh (level n) in let p:=childP n in let E:=trainResult q p (value q D) in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 length W=S q -> (Ew W=4*value q D+4)%Z ->
 (exitCost (exitSize n) E<=16*p4 (exitSize n))%Z.
Proof.
 intros q p E R L V.
 destruct (parent_train _ _ _ _ (parent_range n D R) L V) as (X & k & A & B & _).
 pose proof (Ew_ub X) as U. rewrite A,B,<-p4_eq,fourS in U. fold (exitSize n) E in U.
 pose proof (p4_Lp (exitSize n-1)) as H.
 replace (S (exitSize n-1)) with (exitSize n) in H by (unfold exitSize,trainExit;lia).
 pose proof (four_pos (exitSize n)). unfold exitCost. rewrite fourS. change (E<=4*p4 (exitSize n)-4)%Z in U. lia.
Qed.
