From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e203_ret lin3e216_room lin3e213_train lin3e368_opening lin3e373_cost lin3e240_guard lin3e377_budget lin3e245_fire lin3e379_both lin3e380_budget lin3e251_deposit.
Import ListNotations.
From L3 Require Import lin3e384_deficit lin3e382_fund lin3e20_zone lin3e371_end lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition highQ n := PEof (front4 (level n)).
Definition returnSize n := endHeight (highQ n) (exitHeight n).
Definition returnReserve n := (2*power (returnSize n))%Z.
Theorem high_scale n :
 branch n=false -> scales4 (highQ n) (exitHeight n).
Proof.
 intro Br. pose proof (regular_below n Br) as U. pose proof (proj1 (regular_price n)) as L.
 assert (D:5<=front4 (level n)) by (unfold front4,Pnx;lia).
 unfold scales4,highQ,PEof. lia.
Qed.
Lemma return_size n :
 Z.of_nat (returnSize n)=(Z.of_nat (exitHeight n)+2*Z.of_nat (fourthSize (level n))+3)%Z.
Proof.
 unfold returnSize,endHeight,highQ,PEof,front4,fourthSize. lia.
Qed.
Lemma six_height : Z.of_nat (returnSize 2)=15983280%Z.
Proof.
 rewrite return_size,height_six. change (level 2) with 6. rewrite (proj2 contact_sizes). reflexivity.
Qed.
Theorem protect n m :
 let ka:=level n in let C:=(savedBill n+returnReserve n+2*power (regularCost ka))%Z in
 branch n=false -> returnSize n+4<=m ->
 jumpBudget ka (3*p4 m-C)%Z.
Proof.
 intros ka C Br Room.
 pose proof (credit_room n (exitHeight n+4) Br (le_n _)) as B.
 fold ka in B. unfold jumpBudget in B |- *. cbv zeta in B |- *.
 unfold charge in B. fold ka in B.
 assert (L:exitHeight n+4<=returnSize n+3) by (unfold returnSize,endHeight;lia).
 pose proof (compare_p4 _ _ L).
 pose proof (compare_p4 (S (returnSize n+3)) m ltac:(lia)) as A.
 rewrite fourS in A. pose proof (four_pos (returnSize n+3)).
 unfold C,returnReserve,power. rewrite <-!p4_eq. unfold power in B. rewrite <-!p4_eq in B. lia.
Qed.
Lemma far_room z : Z.of_nat z=15983280%Z -> z+4<=N.to_nat 16411559-16.
Proof. intro E. apply Nat2Z.inj_le. rewrite Nat2Z.inj_add,E. lia. Qed.
