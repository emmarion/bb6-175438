From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e51_wake.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train.
Import ListNotations.
From L3 Require Import lin3e213_contact lin3e38_lvk lin3e213_train lin3e212_merge lin3e213_pair lin3e216_room lin3e9_inv lin3e220_boundary lin3e220_merge lin3e220_branches lin3m2_ahalf lin3e220_choice lin3e449_law lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem wide_choice ka i j rho m w l Xs p r :
 paidWide ka i j rho m -> 4<=w ->
 let q:=sizeM ka in let d:=signedM ka i j w in let B:=massM ka rho m w in
 let X:=ls l (btoks Xs) in let c:=endAt q p d B X r in
 mergedM ka l Xs w (trainR (dts p) r) rho m -[tm]->* c /\
 PairBoundary q p d B X r c /\
 ((Z.of_nat w<billM ka i j+4)%Z <-> (1<=atJ q d)%N) /\
 ((billM ka i j+4<=Z.of_nat w)%Z <-> atJ q d=0%N) /\
 ((d+Z.of_nat (cOv q)<=0)%Z ->
    Z.of_nat (residueM ka i j w)=(-d-Z.of_nat (cOv q))%Z /\
    c -[tm]->+ released q p d (countM ka i j) l Xs r).
Proof.
 intros (I & D & G & _) W q d B X c.
 assert (J:(rho<=maxSN (evenF q))%N) by (change (rho<=LpN (sizeM ka)-1)%N;lia).
 assert (E:debt q rho (w-4)=d).
 { unfold debt,d,signedM,q,evenF,sizeM,demand in *. lia. }
 pose proof (signed_contact q rho (N.to_nat m) (w-4) p X r J) as P.
 cbv zeta in P. rewrite E in P. fold B in P. destruct P as (U & H).
 split;[exact U|]. split;[exact H|].
 destruct (select_contact _ _ _ _ _ _ _ H) as (A & A0 & _).
 split;[unfold d,signedM in *;lia|]. split;[unfold d,signedM in *;lia|].
 intro Z0. pose proof (full_pair q p d B l Xs r c H Z0) as V.
 cbv zeta in V. replace (B-(cellsFN (evenF q) 0+Z.to_nat (-d))) with (countM ka i j) in V.
 - exact V.
 - unfold B,massM. fold q. rewrite (count_zero _ _ _ _ _ J E ltac:(lia)).
   unfold countM. lia.
Qed.
Lemma wide_ample ka i j rho m w z :
 5<=sizeM ka -> S (sizeM ka)<=z ->
 paidWide ka i j rho m -> (2*p4 z<=Z.of_nat w)%Z ->
 (signedM ka i j w+Z.of_nat (cOv (sizeM ka)) <= -p4 z)%Z.
Proof.
 intros K Q (_ & _ & _ & _ & H) W.
 pose proof (compare_p4 _ _ Q) as Y. rewrite fourS in Y.
 pose proof (lin3e38_lvk.p4_lin _ K) as T. rewrite <-p4_eq in T.
 pose proof (proj1 (cOv_spec (sizeM ka))). unfold signedM. lia.
Qed.
