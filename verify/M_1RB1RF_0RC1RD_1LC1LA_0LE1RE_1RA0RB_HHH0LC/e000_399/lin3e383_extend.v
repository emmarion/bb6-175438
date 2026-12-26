From L3 Require Import lin3e382_floor.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e20_zone lin3e216_room lin3e213_train lin3e233_train lin3e366_train lin3e236_deposit lin3e245_fire lin3e380_train lin3e380_budget lin3e251_deposit lin3e253_space.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma too_short n h y :
 let ka:=level n in let e:=exitHeight n in
 S e<=front4 ka+front4 ka ->
 (Z.of_nat y<=120*p4 e)%Z ->
 (Z.of_nat h<=Z.of_nat y+32*p4 (front3 ka))%Z ->
 (Z.of_nat h<=152*p4 e)%Z /\ ~pre4 ka (waiting4 ka h).
Proof.
 intros ka e D M A.
 assert (B:front3 ka<=e).
 { unfold e,exitHeight,upperSizeD,sizeD,z3,fourthSize,Pnx,ka. lia. }
 pose proof (compare_p4 _ _ B). pose proof (four_pos e).
 split;[lia|]. apply (placement_floor ka (S e) h ltac:(unfold ka,level;lia) D).
 rewrite fourS. lia.
Qed.
