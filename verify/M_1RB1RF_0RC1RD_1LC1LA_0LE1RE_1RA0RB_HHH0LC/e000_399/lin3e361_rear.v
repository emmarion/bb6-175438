From L3 Require lin3e360_limit.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e36_resK lin3e197_turn lin3e209_supply lin3e216_room lin3e213_train lin3e226_descent lin3e361_train lin3e361_end lin3e361_merge lin3e360_head lin3e360_gap lin3e360_pair lin3e361_credit lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma long_rear ka i c v b :
 3<=ka -> S i<=i0K ka ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 Z.of_nat b=leftE ka i c v -> long_space (PK ka) b.
Proof.
 intros H J V B.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (compare_p4 (S (S (S (sizeE (PK ka))))) (S (next_size (P0K ka)))
   ltac:(unfold sizeE,tailSize,PK,next_size,end_size,tsize;lia)) as M.
 rewrite (base_scale (S (sizeE (PK ka)))),base_scale,fourS in M.
 pose proof (compare_p4 (baseE ka) (sizeE (PK ka)) ltac:(unfold baseE,sizeE,tailSize,PK;lia)).
 pose proof (compare_p4 (S (S (PbK ka))) (baseE ka) ltac:(unfold PbK,baseE;lia)).
 pose proof (p4_Lp (baseE ka-1)) as L. replace (S (baseE ka-1)) with (baseE ka) in L
  by (unfold baseE;lia).
 pose proof (lin3e360_limit.entry_upper ka i H J).
 pose proof (four_pos (baseE ka)).
 unfold leftE,offsetE,startCost,exitCost in B. rewrite (fourS (baseE ka)) in B.
 unfold long_space. lia.
Qed.
Lemma both_spaces ka nn i a c b v g :
 3<=ka -> S i<=i0K ka -> fitsK ka nn -> a+4<=nn ->
 birth_cost (P0K ka) c -> Z.of_nat g=creditA ka i a c ->
 (25000*p4 (P0K ka)<=Z.of_nat g)%Z ->
 (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 Z.of_nat b=leftE ka i c v ->
 short_space (PK ka) g /\ long_space (PK ka) b.
Proof.
 intros H J F A B G L V E. split;[|exact (long_rear _ _ _ _ _ H J V E)].
 pose proof (PZ ka H). pose proof (lZ ka H). pose proof (four_pos (P0K ka)).
 split;[unfold PK;lia|]. split;[lia|]. rewrite G. exact (credit_bound _ _ _ _ _ H J B F A).
Qed.
