From L3 Require Import lin3e382_instances.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e221_loop lin3e20_zone lin3e35_kap lin3e222_child lin3e36_res lin3e233_train lin3e230_fire lin3e366_train lin3e373_return lin3e371_drain lin3e371_end lin3e224_cross lin3e368_opening lin3e366_join lin3e359_end lin3e209_supply lin3e222_guard lin3e236_deposit lin3e238_cross lin3e377_budget lin3e35_hcr lin3e245_fire lin3e380_budget lin3e251_deposit.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition missing ka := 3*P0K ka+6.
Theorem regular_deficit n :
 let ka:=level n in
 branch n=false -> installBound ka=exitHeight n+missing ka.
Proof.
 intros ka Br. rewrite height_eq by exact Br. fold ka.
 unfold installBound,missing,regularCost,jumpSize,front4,front3,fourthSize,
   third,throughD,endHeight,qHigh,depthD,sizeD,z3,above,childWidth,
   spanD,next_size,end_size,tsize,upperP,even4,Pnx,PK.
 try unfold front3,upperP,Pnx,PK. lia.
Qed.
Theorem deficit_scale ka :
 3<=ka -> (Z.of_nat (missing ka)=23*4^Z.of_nat ka-5)%Z.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)).
 unfold missing. lia.
Qed.
Lemma regular_below n :
 let ka:=level n in branch n=false -> S (exitHeight n)<=front4 ka+front4 ka.
Proof.
 intros ka Br.
 pose proof (regular_deficit n Br) as E. fold ka in E.
 pose proof (deficit_scale ka ltac:(unfold ka,level;lia)).
 pose proof (Z.pow_le_mono_r 4 1 (Z.of_nat ka) ltac:(lia) ltac:(unfold ka,level;lia)) as A.
 change (4^1)%Z with 4%Z in A. unfold installBound in E. lia.
Qed.
