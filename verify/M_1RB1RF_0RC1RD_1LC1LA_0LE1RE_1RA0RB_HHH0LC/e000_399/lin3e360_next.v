From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e205_turn lin3e36_resK lin3e89_pop lin3e210_pair lin3e197_turn lin3e216_room lin3e213_train lin3e360_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem next_base ka nn a y :
 3<=ka -> fitsK ka nn -> a+2<=nn ->
 (p4 (S (baseE ka))<=Z.of_nat y)%Z ->
 (Z.of_nat (gapNext ka a y)=Z.of_nat y-2-roomK ka a /\
   3*p4 (baseE ka)<=Z.of_nat (gapNext ka a y))%Z /\
 forall l r, input ka (i0K ka+a) y l r -[tm]->+ atNext ka a y l r.
Proof.
 intros H F A Y.
 pose proof (low_room ka nn a H F A) as T.
 pose proof (compare_p4 (S (S (S (P0K ka)))) (baseE ka) ltac:(unfold baseE;lia)) as K.
 rewrite !base_scale in K. rewrite fourS in Y.
 pose proof (four_pos (S (P0K ka))).
 split;[unfold gapNext;lia|].
 intros l r. unfold input,atNext.
 apply (pop_arr ka nn a l [2;y] [Tp] r (y-2) (gapNext ka a y) (mk6 *> r) H F A).
 - repeat constructor;lia.
 - reflexivity.
 - apply peel. lia.
 - unfold gapNext; lia.
Qed.
