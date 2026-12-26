From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e228_loop lin3e223_place lin3e236_turns lin3e20_zone lin3e216_room lin3e213_train lin3e236_deposit lin3e237_amount lin3e238_guard lin3e238_cross lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma contact_room ka z y h :
 front3 ka+5<=z<=front3 ka+front3 ka ->
 (Z.of_nat y<=120*p4 z)%Z ->
 (p4 z<=3*Z.of_nat h)%Z -> (Z.of_nat h<=Z.of_nat y+32*p4 (upperP ka))%Z ->
 4100<=h /\ (2*Z.of_nat h<=p4 (even4 ka))%Z.
Proof.
 intros (B & U) Y G H.
 set (p:=front3 ka+front3 ka) in *.
 pose proof (compare_p4 7 z ltac:(unfold front3,Pnx in B;lia)) as D.
 change (16384<=p4 z)%Z in D.
 pose proof (compare_p4 _ _ U).
 pose proof (compare_p4 (S (upperP ka)) p ltac:(unfold p,front3,Pnx;lia)) as E.
 replace (even4 ka) with (S (S (S (S p)))) by (unfold p,even4;lia).
 rewrite fourS in E. rewrite !fourS. split;lia.
Qed.
Lemma guard_saved ka i t rs y :
 3<=ka -> rs<>[] -> ready4 ka i t rs y ->
 window ka i t 16 -> length rs<=32 ->
 16*length rs+2*(ka+7)+2+6+8*t<=4*i ->
 allows3 ka (budget3 ka (last rs 0%Z)).
Proof.
 intros K R A W L E.
 exact (guard3 ka i t rs y 16 K R (proj1 (proj1 A)) W ltac:(lia) ltac:(lia)).
Qed.
