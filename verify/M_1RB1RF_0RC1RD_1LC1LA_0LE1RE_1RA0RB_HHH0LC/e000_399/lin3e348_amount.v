From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e213_train lin3e216_room lin3e229_hit lin3e230_cost lin3e227_upper lin3e38_sz lin3e42_fast lin3e20_zone lin3e257_div lin3e292_room lin3e292_price lin3e292_send.
Import ListNotations.
From L3 Require Import lin3e276_stop lin3e297_threshold lin3e348_band lin3e348_mod lin3e297_weight lin3e299_loose lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition window4 p q G :=
 267*p4 (p+q)<=Z.of_N G<=460*p4 (p+q) /\ Z.of_N G mod 4=1.
Theorem short_amount P p x g gf :
 let q:=S (Pnx P) in let G:=Z.to_N (thirdGap P gf) in
 RegA P -> separation q p -> 0<=x -> 4*x<=4^Z.of_nat P ->
 0<=hitValue P x (Z.of_N g) -> 0<=thirdGap P gf ->
 short_input P x g gf ->
 thirdGap P gf mod 4=0 -> token P x g mod 4=1 ->
 choice P x g G=false /\ window4 p q (amount P x g G p-2)%N.
Proof.
 intros q G R S0 X U H L [A B] M T.
 assert (E:Z.of_N G=thirdGap P gf) by (unfold G;rewrite Z2N.id;lia).
 rewrite <- E in M,B.
 pose proof (proj2 (read_four P x g G M)) as O.
 pose proof (weight_four _ _ _ _ R X M T) as W.
 pose proof (narrow_read P x g G R H A B) as N0.
 pose proof (weight_limit P x g G R U H B) as J.
 pose proof (short_band _ _ _ _ S0 N0 J) as V.
 pose proof (short_mod q p (reading P x g G) (weight P x g G)) as C.
 assert (D:4<=p4 (p+q)) by (exact (compare_p4 1 (p+q) ltac:(destruct S0;lia))).
 split;[exact O|].
 unfold amount,returned. fold q. unfold choice in O. rewrite O.
 unfold window4. lia.
Qed.
Theorem offer_bounds P p G u :
 let q:=S (Pnx P) in
 RegSz (Pnx P) -> separation q p -> window4 p q G ->
 Z.of_N G-9*p4 q<=u<=Z.of_N G+p4 P ->
 256*p4 (p+q)<=u-tollL (Pnx P)<=512*p4 (p+q).
Proof.
 intros q R S0 [H _] B.
 pose proof (toll_room _ R) as T. fold q in T.
 pose proof (proj2 (costs_positive _ R)).
 pose proof (compare_p4 (S q) (p+q) ltac:(destruct S0;lia)) as V.
 rewrite fourS in V.
 pose proof (compare_p4 P q ltac:(unfold q,Pnx;lia)).
 pose proof (four_pos q). lia.
Qed.
