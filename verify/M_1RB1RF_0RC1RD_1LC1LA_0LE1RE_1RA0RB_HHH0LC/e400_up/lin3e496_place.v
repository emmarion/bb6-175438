From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e212_merge lin3e83_law lin3e12_place lin3s3_ret lin3e92_inv lin3e89_climb lin3e9_unit lin3e9_inv lin3e493_land lin3e494_front lin3e494_follow lin3e486_front lin3e494_place lin3e496_extra lin3e496_fund lin3e223_lower lin3e223_place lin3e223_token lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem place_token ka a t X y l r :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> 2+t<=9 ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 (3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t))%Z /\
 upperWalk ka (two_in ka a l) (stripe ka a t) X y r -[tm]->+
 placed ka i (S t) l w (nextRear ka y r).
Proof.
 intros H I J A i w.
 destruct (lower_from_range ka i t X H I A) as (X0 & W & V).
 fold w in W,V. split;[exact W|]. split;[exact V|].
 set (G:=N.of_nat (6*Lp (upperP ka))). set (R:=trainS (upperP ka) (N.of_nat y) r).
 pose proof (extra_wipe ka a t l G R X H I ltac:(lia)) as Run.
 unfold G in Run. rewrite Nat2N.id in Run.
 replace (N.of_nat (6*Lp (upperP ka))+2)%N with (N.of_nat (6*Lp (upperP ka)+2)) in Run by lia.
 destruct (follow ka a t l (X-2)%N (nextRear ka y r) H I J ltac:(lia)) as (Y & S1 & U & D & P).
 fold i in Y,S1,U,D,P.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 pose proof (proj1 (early_data ka i (2+t) H ltac:(lia) I)) as T.
 fold p z in T. pose proof (KR_K ka ltac:(lia)) as E. fold p in E.
 assert (Pl:placeB p s (X-2-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[lia|exact S1|]. fold p. clear - V E T D X0. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (stripe ka i t))) (nextRear ka y r)
    ltac:(unfold p,PK;lia) Pl) as Q.
 rewrite dts_train in Q by (unfold p,PK;lia).
 eapply progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact P|].
 unfold placed. rewrite extend_stripe. unfold walkS,trainS. fold p.
 rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
    by (clear - T U;lia). exact Q.
Qed.
