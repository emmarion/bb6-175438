From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e20_zone lin3e203_ret lin3e216_room lin3e213_train lin3e233_mark lin3e233_train lin3e366_train lin3e371_end lin3e368_opening lin3e373_cost lin3e375_size lin3e240_guard lin3e377_exit lin3e377_budget lin3e377_guard lin3e377_date lin3e245_fire lin3e379_both.
Import ListNotations.
From L3 Require Import lin3e380_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition exitHeight n := upperSizeD (fourthSize (level n)) (shape n).
Definition savedBill n := (2*power (exitHeight n))%Z.
Definition charge n := (savedBill n + 2*power (regularCost (level n)))%Z.
Lemma scales_upper n :
 branch n=false -> scales3 (fourthSize (level n)) (shape n-2).
Proof.
 intro E. pose proof (reentry_scale n).
 unfold shape. rewrite E. rewrite odd_size. unfold scales4,scales3,endSize,endHeight in *. lia.
Qed.
Lemma height_eq n : branch n=false ->
 exitHeight n=regularCost (level n)+fourthSize (level n)+3.
Proof.
 intro E. pose proof (scales_upper n E) as S0a.
 assert (Eq:shape n=regularCost (level n)) by (unfold shape,middleSize;rewrite E;reflexivity).
 unfold exitHeight,upperSizeD,sizeD,z3. unfold scales3 in S0a. lia.
Qed.
Lemma credit_room n m :
 let ka:=level n in
 branch n=false -> exitHeight n+4<=m ->
 jumpBudget ka (3*p4 m-charge n)%Z.
Proof.
 intros ka E H. pose proof (height_eq n E) as T. fold ka in T.
 assert (D:4<=fourthSize ka) by (unfold fourthSize,Pnx;lia).
 pose proof (enough_regular ka (exitHeight n) ltac:(lia)) as A.
 unfold jumpBudget in A |- *. unfold charge,savedBill. fold ka.
 unfold power in A |- *. rewrite <-!p4_eq in A |- *.
 pose proof (compare_p4 (S (exitHeight n+3)) m ltac:(lia)) as B.
 pose proof (compare_p4 (exitHeight n) (exitHeight n+3) ltac:(lia)).
 rewrite fourS in B. pose proof (four_pos (exitHeight n)). cbv zeta in A |- *. rewrite <-p4_eq. lia.
Qed.
Lemma height_six : Z.of_nat (exitHeight 2)=7944539%Z.
Proof.
 rewrite height_eq by reflexivity. rewrite !Nat2Z.inj_add.
 change (level 2) with 6. rewrite regular_six,(proj2 contact_sizes). reflexivity.
Qed.
