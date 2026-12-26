From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e484_pre lin3w_wipe.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e17_val lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3w_episodes lin3c3_marker.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e83_law lin3e12_place lin3e92_inv lin3e89_climb lin3e9_unit lin3e9_inv lin3e496_fund lin3e223_place lin3e223_token lin3e506_follow lin3e13_turn lin3e212_merge lin3s3_ret lin3e486_front lin3e493_land lin3e494_range lin3e494_front lin3e494_place lin3e484_both lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem stripe_hidden ka i t l G r Ke W0 r0 :
 6<=ka -> 2*(2+t)+5<=i+2<=12*ka ->
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0=[S0]^^(N.to_nat G) *> r ->
 lin3w_wipe.CHr (two_in ka i l) (Ke++btoks (stripe ka i t)) W0 r0 -[tm]->+
 lin3e484_pre.before_child ka (i+2) l (lin3e494_front.trail (each ka i t) G r).
Proof.
 intros K [I J] E F B. set (X:=Z.to_N (amount ka i)). set (xs:=each ka i t).
 pose proof (proj1 (strip_start ka i K J)) as A.
 assert (D:Forall (fun x=>(2<=x)%N) (X::xs)).
 { constructor;[unfold X;lia|]. unfold xs,each. apply Forall_map. apply Forall_forall.
   intros j H. apply in_seq in H. pose proof (proj1 (old_token ka i j K ltac:(lia) ltac:(lia))). lia. }
 apply (proj2 (strip_start ka i K J) l _ (Ke++btoks (rev (X::xs))) W0 r0
   (proj2 (Forall_app _ _ _) (conj E (btoks_ge2 _ (Forall_rev D)))) F).
 pose proof (e13_trail Ke X xs W0 r0 E F D) as L.
 replace (N.to_nat (X-2)) with (Z.to_nat (amount ka i)-2) in L by (unfold X;lia).
 rewrite B in L. change ([S1]^^6) with mk6 in L. rewrite trail_strip in L. exact L.
Qed.
Theorem place_under ka a t X l r Ke W0 r0 :
 6<=ka -> 2*(2+t)+5<=a+2<=12*ka -> lowerTrail ka (a+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z -> Forall (le 2) Ke -> lin3w_wipe.startsPO' W0=true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0=[S0]^^(N.to_nat (X-2)) *> r ->
 let i:=a+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 (3*Z.of_nat w=3*Z.of_N X+14-4*tokJ ka i (2+t))%Z /\
 lin3w_wipe.CHr (two_in ka a l) (Ke++btoks (stripe ka a t)) W0 r0 -[tm]->+
 placed ka i (S t) l w r.
Proof.
 intros H I J A Hk Hw Hr i w.
 destruct (lower_from_range ka i t X H I A) as (X0 & W & V).
 fold w in W,V. split;[exact W|]. split;[exact V|].
 pose proof (stripe_hidden ka a t l (X-2)%N r Ke W0 r0 H I Hk Hw Hr) as Run.
 destruct (full_follow ka a t l (X-2)%N r H I J ltac:(lia)) as (Y & S1 & U & D & P).
 fold i in Y,S1,U,D,P.
 set (p:=PK ka) in *. set (z:=remT ka i (2+t)) in *.
 set (s:=exS p (Z.to_N z)) in *. set (k:=exN p (Z.to_N z)) in *.
 pose proof (proj1 (early_data ka i (2+t) H ltac:(lia) I)) as T.
 fold p z in T. pose proof (KR_K ka ltac:(lia)) as E. fold p in E.
 assert (Pl:placeB p s (X-2-4)=Some (N.of_nat w)).
 { apply (placeB_K ka);[lia|exact S1|]. fold p. clear - V E T D X0. lia. }
 pose proof (e12_placeB p s k _ _ (ls l (btoks (stripe ka i t))) r
    ltac:(unfold p,PK;lia) Pl) as Q.
 rewrite dts_train in Q by (unfold p,PK;lia).
 eapply progress_trans;[exact Run|]. eapply evstep_progress_trans;[exact P|].
 unfold placed. rewrite extend_stripe. unfold walkS,trainS. fold p.
 rewrite Nat2N.id. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (Z.to_N (tokJ ka i (2+t)))) with (6+3*N.to_nat s+N.to_nat k)
    by (clear - T U;lia). exact Q.
Qed.
