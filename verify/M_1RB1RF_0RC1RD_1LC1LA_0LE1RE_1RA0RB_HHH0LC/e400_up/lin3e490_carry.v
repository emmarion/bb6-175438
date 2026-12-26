From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3e35_kap lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e83_law lin3e92_inv lin3e92_crossz lin3e9_inv lin3e480_prices lin3e134_tok lin3e484_both lin3e9_unit lin3e486_land lin3e20_asc lin3s3_ret lin3e486_front lin3e486_cross lin3e490_extra.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem cross_extra ka i l k r :
 (6<=ka)%nat -> (8<=i)%nat -> (i+2<=2*ka)%nat -> (4096<=k)%nat ->
 let j:=(i+2)%nat in let P:=PK ka in let t:=remT ka j 3 in
 let s:=exS P (Z.to_N t) in let n:=exN P (Z.to_N t) in
 0<=t /\ (s<=2*LpN (S P))%N /\ 3*Z.of_N s+Z.of_N n=KR P-3*t /\
 Z.of_N (bOf (S P) s)=KR P-4*t /\
 after_train_in ka i l k r -[tm]->+
 crossed_at ka j l k (mk6 *> r).
Proof.
 intros K I J B j P t s n.
 assert (H:(6<=ka)%nat) by lia.
 assert (A:(10<=j<=2*ka)%nat) by (unfold j;lia).
 pose proof (proj1 (early_price ka i 2 H ltac:(lia) ltac:(lia) ltac:(unfold expZ;lia))) as C.
 pose proof (capK_big ka ltac:(lia)) as D.
 set (Y:=Z.to_N (tokJ ka i 2)).
 assert (V:4098<=Z.of_N Y /\ Z.of_N Y=tokJ ka i 2) by (unfold Y;lia).
 pose proof (extra_token ka i l k r H I J) as Run.
 set (u:=remT ka j 2). set (z:=Z.to_N u).
 assert (Q:(1<=P)%nat) by (unfold P,PK;lia).
 destruct (rem_amount ka j H ltac:(lia)) as (E & [U _]).
 fold u in E,U. fold P in E.
 assert (Z:Z.of_N z=u) by (unfold z;lia).
 destruct (e9_child P Q z (proj1 (both_landings ka j K A))) as (S1 & _ & T & Hb & Step).
 set (L:=ls l [2;Z.to_nat (amount ka j)]%nat).
 specialize (Step L (Y-2)%N (mk6 *> [S0]^^k *> mk6 *> r) ltac:(lia)).
 replace (N.to_nat z) with (Z.to_nat u) in Step by lia.
 rewrite <- (KR_KU _ Q) in T.
 set (a:=exS P z) in *. set (b:=exN P z) in *.
 set (G:=(Y-2-4)%N) in *.
 pose proof (third_gap ka i H I J) as F. fold j P t u in F.
 destruct (proj2 (rem_amount3 ka j H ltac:(lia))) as (LB & _). fold t in LB. assert (T0:0<=t) by lia.
 assert (E3:(G-bOf (S P) a)%N=Z.to_N t) by (unfold G;lia).
 pose proof (proj2 (both_landings ka j K A)) as Land. fold P t in Land. rewrite <-E3 in Land.
 destruct (e9_unit P Q a b G (N.of_nat k) L (mk6 *> r) S1 ltac:(unfold G;lia) Land ltac:(lia))
   as (S2 & _ & T2 & Hb2 & Step2).
 rewrite E3 in S2,T2,Hb2,Step2. rewrite Z2N.id in T2,Hb2 by exact T0.
 fold s n in S2,T2,Hb2,Step2. rewrite <-(KR_KU _ Q) in T2.
 split;[exact T0|]. split;[exact S2|]. split;[lia|]. split;[exact Hb2|].
 eapply progress_evstep_trans;[exact Run|].
 eapply evstep_trans;[exact Step|]. rewrite Nat2N.id in Step2.
 unfold crossed_at,kept_at,Arr. fold P t s n.
 change (btoks [Z.to_N (tokJ ka j 2); Z.to_N (amount ka j)]) with
   ([2;N.to_nat (Z.to_N (tokJ ka j 2))]++[2;N.to_nat (Z.to_N (amount ka j))])%nat.
 rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka j 2))) with
   (6+3*N.to_nat a+N.to_nat b)%nat by lia.
 replace (N.to_nat (Z.to_N (amount ka j))) with (Z.to_nat (amount ka j)) by lia.
 exact Step2.
Qed.
