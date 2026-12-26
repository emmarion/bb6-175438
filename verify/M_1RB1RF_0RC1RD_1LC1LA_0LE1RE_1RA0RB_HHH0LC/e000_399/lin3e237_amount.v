From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e223_place lin3e227_relay lin3e229_facts lin3e230_fire lin3e236_measure lin3e236_turns lin3e236_deposit lin3e237_value lin3e237_cycle lin3e237_affine lin3e230_cost.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition budget3 ka u := (give3 ka u+60+cost3 ka (next3 ka u))/15.
Definition balance3 ka u G := signed3 ka u G/15.
Lemma previous3 ka u a :
 (2<=a)%N -> 15*(Z.of_N a-6)=give3 ka u ->
 balance3 ka (next3 ka u) (Z.of_nat (N.to_nat a-2))=budget3 ka u.
Proof.
 intros L E. unfold balance3,budget3,signed3. rewrite <-E. f_equal. lia.
Qed.
Definition amounts3 ka u G r X :=
 15*r=signed3 ka u G /\ r=balance3 ka u G /\
 15*(X-6)=give3 ka u /\
 synced ka (next3 ka u) (X-2) /\
 (synced ka u G -> balance3 ka (next3 ka u) (X-2)=lam3*r+kap3K ka).
Lemma measure_cycle ka i t rs y g gf rho m s inc :
 let st:=triple ka i t rs y in let P:=upperP ka in
 let x:=highLast ka (balanceAt ka (thrice nextEight i) (thrice twoExtra t)) st in
 let G:=Z.to_N (thirdGap P gf) in
 (3<=ka)%nat -> rs<>[] -> ready4 ka i t rs y ->
 trainGap st=g -> backGap st=gf -> Z.of_nat y<=2*thirdGap P gf ->
 measured ka x g rho m s inc ->
 amounts3 ka (last rs 0) (Z.of_nat (y-2)) (Z.of_N G-Z.of_N (bOf (third ka) s))
    (Z.of_N (deposit s m inc)).
Proof.
 intros st P x G K R H A B Y M.
 pose proof (proj2 (cycle_values _ _ _ _ _ K R H)) as U. fold st in U.
 rewrite A,B in U. destruct (measured_data _ _ _ _ _ _ _ M) as (T & D).
 destruct (U _ _ T D) as (E & F).
 assert (W:Z.of_N G=thirdGap P gf) by (unfold G;lia).
 set (u:=last rs 0) in *.
 assert (Z0:15*(Z.of_N G-Z.of_N (bOf (third ka) s))=signed3 ka u (Z.of_nat (y-2))).
 { rewrite W. exact F. }
 split;[exact Z0|]. split.
 - unfold balance3. rewrite <-Z0,Z.mul_comm,Z.div_mul by lia. reflexivity.
 - split;[exact E|]. split.
   + exact (sh0G_next _ _ _ _ _ _ _ _ _ _ _ _ E).
   + intro Sync. unfold balance3. rewrite (signed_step _ _ _ _ _ Sync Z0 E).
     rewrite Z.mul_comm,Z.div_mul by lia. reflexivity.
Qed.
