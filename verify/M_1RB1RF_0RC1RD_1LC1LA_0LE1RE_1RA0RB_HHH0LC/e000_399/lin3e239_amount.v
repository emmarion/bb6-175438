From L3 Require lin3r20_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e230_fire lin3e213_train lin3e216_room.
Import ListNotations.
From L3 Require Import lin3e239_cells lin3e107_cfold lin3e190_merge lin3e233_word lin3e233_middle lin3e233_pass lin3e233_train lin3e234_scale lin3e234_paid lin3e234_down lin3e221_loop lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem returned_upper n I b B X t j amount a :
 let p:=span3 n in let q:=third (level n) in let f:=even3 n in
 middle q I -> Z.of_nat B<=8192*p4 q -> (t<=3)%nat ->
 Rep (firstOdd q I) X (N.of_nat t) ->
 amount=((B-(j+t))+clS (firstOdd q I) X+t+olen1 (lastObj p (paid3 n))+(b-paid3 n))%nat ->
 Z.of_N a=5+Z.of_nat amount+evenValue n I b+lin3e190_merge.bias [] f tE ->
 Z.of_N a<=4*p4 f.
Proof.
 intros p q f M U Z0 R E Y.
 pose proof (proj2 (train_scale n)) as H. fold p q in H.
 pose proof (object_bound q p I X t (paid3 n) H R) as O.
 rewrite paid3_eq in O. fold p in O.
 pose proof (proj1 (proj2 (train3_range _ _ _ H M))) as T.
 assert (G:lin3e190_merge.bias [] f tE= -4*Z.of_nat f-8).
 { unfold lin3e190_merge.bias,normal. cbn [lin3r20_round.baseF tlen tc length]. lia. }
 rewrite G in Y. unfold evenValue in Y. fold p q in Y.
 assert (F:p4 f=64*p4 (z3 q p)).
 { change (p4 (S (S (S (z3 q p))))=64*p4 (z3 q p)). rewrite !fourS. lia. }
 destruct H as (A & D).
 pose proof (compare_p4 p q ltac:(lia)).
 pose proof (compare_p4 (S (S (S (S q)))) (z3 q p) ltac:(unfold z3;lia)) as C.
 rewrite !fourS in C. pose proof (four_pos q). lia.
Qed.
