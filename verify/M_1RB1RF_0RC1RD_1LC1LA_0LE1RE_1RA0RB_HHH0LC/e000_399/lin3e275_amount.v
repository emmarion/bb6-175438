From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e216_room lin3e249_fall lin3e249_room lin3e247_paid lin3e213_contact lin3e249_guard lin3e249_range lin3e249_end lin3e249_pass lin3e213_train lin3r20_round lin3e38_lvk lin3e239_cells lin3e190_merge lin3e214_end lin3e240_guard lin3e107_cfold lin3e233_pass lin3e233_mark lin3e233_word lin3e233_train lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma short_amount q p I b B X t j :
 scales3 q p -> Z.of_nat B<=8192*p4 q -> (t<=3)%nat ->
 Rep (firstOdd q I) X (N.of_nat t) -> Z.of_nat b<=p4 (z3 q p) ->
 Z.of_nat ((B-(j+t))+clS (firstOdd q I) X+t+
    olen1 (lastObj p (paid4 p))+(b-paid4 p))<=9000*p4 (size5 q p).
Proof.
 intros H M U R D.
 pose proof (object_bound q p I X t (paid4 p) H R) as O.
 rewrite paid4_eq in O.
 destruct H as (P & Q).
 pose proof (compare_p4 p q ltac:(lia)).
 pose proof (compare_p4 q (size5 q p) ltac:(unfold size5,z3;lia)).
 pose proof (compare_p4 (z3 q p) (size5 q p) ltac:(unfold size5;lia)).
 pose proof (four_pos q). lia.
Qed.
Lemma token5_upper q p D B a :
 scales5 q p -> within5 q (value q D) ->
 Z.of_nat B<=9000*p4 q -> Z.of_N a=token5 q p D B ->
 Z.of_N a<=64*p4 (p+q).
Proof.
 intros H M U E.
 pose proof (proj1 (proj2 (train5_bounds _ _ _ H M))) as R.
 pose proof (proj2 (proj2 (wake_space _ _ (proj1 H)))) as T.
 set (z:=(p+q)%nat) in *.
 assert (G:(lin3e190_merge.bias [] (final5 z) tE= -4*Z.of_nat (final5 z)-8)%Z).
 { unfold lin3e190_merge.bias,lin3e190_merge.normal. cbn [baseF tlen tc length]. lia. }
 unfold token5,endV5 in E. fold z in E. rewrite G in E.
 destruct H as ((P & Q) & _).
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (compare_p4 p q ltac:(lia)).
 pose proof (compare_p4 (10+q) z ltac:(unfold z;lia)) as C.
 rewrite p4plus in C. change (p4 10) with 1048576 in C.
 unfold word5 in E. pose proof (four_pos q). lia.
Qed.
