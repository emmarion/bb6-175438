From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_fresh lin3e237_cycle lin3e245_fire lin3e245_last lin3e236_deposit lin3e230_cost.
Import ListNotations.
From L3 Require Import lin3e252_value lin3e243_range lin3e243_affine lin3e244_cap lin3e251_loaded lin3e39_inst lin3e252_cycle lin3e252_link.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition budget4 ka u := (give4 ka u+60+cost4 ka (next4 ka u))/15.
Definition balance4 ka u G := signed4 ka u G/15.
Lemma previous4 ka u a :
 (2<=a)%N -> 15*(Z.of_N a-6)=give4 ka u ->
 balance4 ka (next4 ka u) (Z.of_nat (N.to_nat a-2))=budget4 ka u.
Proof.
 intros L E. unfold balance4,budget4,signed4. rewrite <-E. f_equal. lia.
Qed.
Definition amounts4 ka u G r X :=
 15*r=signed4 ka u G /\ r=balance4 ka u G /\
 15*(X-6)=give4 ka u /\
 synced4 ka (next4 ka u) (X-2) /\
 (synced4 ka u G -> balance4 ka (next4 ka u) (X-2)=lamT 2*r+kapT ka 2).
Lemma measure_cycle4 ka r h i rs y g gf rho m s inc :
 let st:=fill3 ka r i rs y in let P:=front3 ka in
 let x:=frontLast ka (shift3 ka (3+i) r) st in
 let G:=Z.to_N (thirdGap P gf) in
 (3<=ka)%nat -> rs<>[] -> series3 ka r h -> (5+length rs+i<=h)%nat ->
 aligned3 ka (shift3 ka i r) (freshL rs y) ->
 trainGap st=g -> backGap st=gf -> Z.of_nat y<=2*thirdGap P gf ->
 measured4 ka x g rho m s inc ->
 amounts4 ka (last rs 0) (Z.of_nat (y-2)) (Z.of_N G-Z.of_N (bOf (fourthSize ka) s))
    (Z.of_N (deposit s m inc)).
Proof.
 intros st P x G K R J Len H A B Y M.
 pose proof (proj2 (cycle4_values _ _ _ _ _ _ K R J Len H)) as U. fold st in U.
 rewrite A,B in U. destruct (measured_data4 _ _ _ _ _ _ _ M) as (T & D).
 destruct (U _ _ T D) as (E & F).
 assert (W:Z.of_N G=thirdGap P gf) by (unfold G;lia).
 set (u:=last rs 0) in *.
 assert (Z0:15*(Z.of_N G-Z.of_N (bOf (fourthSize ka) s))=signed4 ka u (Z.of_nat (y-2))).
 { rewrite W. exact F. }
 split;[exact Z0|]. split.
 - unfold balance4. rewrite <-Z0,Z.mul_comm,Z.div_mul by lia. reflexivity.
 - split;[exact E|]. split.
   + exact (sh0G_next _ _ _ _ _ _ _ _ _ _ _ _ E).
   + intro Sync. unfold balance4. rewrite (signed_step4 _ _ _ _ _ Sync Z0 E).
     rewrite Z.mul_comm,Z.div_mul by lia. reflexivity.
Qed.
