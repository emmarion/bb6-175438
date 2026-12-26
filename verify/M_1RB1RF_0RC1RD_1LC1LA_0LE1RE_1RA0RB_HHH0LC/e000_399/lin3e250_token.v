From L3 Require lin3e190_merge.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit lin3e40_l3.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e216_room lin3e243_place lin3e245_fire lin3e249_fall lin3e249_room lin3e247_train lin3e247_paid lin3e213_contact lin3e249_guard lin3e249_range lin3e249_end lin3r20_round lin3e38_lvk lin3e233_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem token5_large q p D B a :
 scales5 q p -> within5 q (value q D) -> Z.of_N a=token5 q p D B ->
 (p4 (p+q)<=Z.of_N (a-2))%Z.
Proof.
 intros H M E.
 pose proof (proj2 (proj2 (train5_bounds _ _ _ H M))) as R.
 set (z:=p+q) in *.
 pose proof (lin3e38_lvk.p4_lin z ltac:(destruct H as ((P & _) & _);unfold z;lia)) as L.
 rewrite <-p4_eq in L.
 assert (G:(lin3e190_merge.bias [] (final5 z) tE= -4*Z.of_nat (final5 z)-8)%Z).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 unfold token5,endV5 in E. fold z in E. rewrite G in E.
 assert (K:10<=z) by (destruct H as ((P & _) & _);unfold z;lia).
 unfold final5 in E. lia.
Qed.
Lemma deposit5_room n v a :
 let ka:=level n in let f:=size5 (fourthSize ka) (span4 n) in
 (p4 (v+f)<=Z.of_N (a-2))%Z ->
 (B0of (front3 ka) (M3K ka)<=Z.of_N (a-2))%Z.
Proof.
 intros ka f A.
 assert (K:odd4 n<=v+f).
 { pose proof (proj1 (train_scale4 n)). unfold f,size5,z3. lia. }
 pose proof (compare_p4 _ _ K).
 pose proof (front_room n (N.to_nat a) ltac:(lia)) as E.
 replace (N.of_nat (N.to_nat a-2)) with (a-2)%N in E by lia. exact E.
Qed.
