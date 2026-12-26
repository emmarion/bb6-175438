From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e20_zone lin3e35_kap lin3e222_child lin3e203_ret lin3e216_room lin3e213_train lin3e233_train lin3e230_fire lin3e366_train lin3e373_return lin3e371_drain lin3e371_end lin3e224_cross lin3e366_join lin3e359_end lin3e209_supply lin3e222_guard lin3e373_cost lin3e236_deposit lin3e375_size lin3e238_cross lin3e240_guard.
Import ListNotations.
From L3 Require Import lin3e376_size lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition regularCost ka :=
 let z:=jumpSize ka (throughD ka (depthD ka)) in
 endHeight (even4 ka) z.
Lemma scale_regular ka :
 let z:=jumpSize ka (throughD ka (depthD ka)) in
 scales4 (even4 ka) z.
Proof.
 intro z. pose proof (regular_room ka). unfold scales4,even4,z. unfold front3,Pnx in *. lia.
Qed.
Lemma enough_regular ka m :
 regularCost ka+4<=m ->
 jumpBudget ka (3*p4 m-2*power (regularCost ka))%Z.
Proof.
 intro M. set (a:=next_size (P0K ka)). set (b:=depthD ka).
 set (c:=throughD ka b). set (z:=jumpSize ka c). set (e:=regularCost ka).
 assert (L:a<=e /\ b<=e /\ c<=e /\ z<=e).
 { unfold e,regularCost,z,c,b,a,jumpSize,throughD,endHeight,qHigh,depthD,sizeD,z3,
     above,spanD,next_size,end_size,tsize,third,upperP,Pnx,PK,childWidth. lia. }
 unfold jumpBudget. fold a b c z e. unfold power. rewrite <-!p4_eq.
 fold e in M. destruct L as (A & B & C & D).
 pose proof (compare_p4 (a+3) (e+3) ltac:(lia)).
 pose proof (compare_p4 (b+3) (e+3) ltac:(lia)).
 pose proof (compare_p4 (c+3) (e+3) ltac:(lia)).
 pose proof (compare_p4 (z+3) (e+3) ltac:(lia)).
 pose proof (compare_p4 (S (e+3)) m ltac:(lia)) as U.
 rewrite fourS in U. pose proof (four_pos m). lia.
Qed.
Lemma regular_six : Z.of_nat (regularCost 6)=3925167%Z.
Proof.
 unfold regularCost,endHeight.
 rewrite Nat2Z.inj_succ,Nat2Z.inj_add,jump_six,(proj2 opening_sizes). reflexivity.
Qed.
