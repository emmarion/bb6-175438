From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e205_turn lin3e205_collision lin3e205_fall lin3e205_pair lin3e208_gaps lin3e197_turn lin3e216_room lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition baseE ka := 2*P0K ka+3.
Definition startCost ka := p4 (S (S (PbK ka))).
Lemma shift_gap ka i c v :
 3<=ka -> S i<=i0K ka -> c<=4 -> (startCost ka<=Z.of_nat v)%Z ->
 let u:=Z.to_nat (startCost ka) in
 (Z.of_nat (gap4 ka i v c)=Z.of_nat (gap4 ka i u c)+Z.of_nat v-startCost ka)%Z.
Proof.
 intros H J C V u.
 assert (A:(Z.of_nat u=startCost ka)%Z).
 { unfold u,startCost. pose proof (four_pos (S (S (PbK ka)))). lia. }
 assert (B:(p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z).
 { rewrite A. unfold startCost,PbK. rewrite !base_scale. pose proof (four_pos (S (P0K ka))). lia. }
 pose proof (before_train _ _ _ _ H J C B) as G.
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) (proj1 B))) as L.
 pose proof (four_pos (S (P0K ka))).
 unfold gap4,lin3e205_fall.spent,gdead,g3,lin3e205_turn.slack in G,L |- *. lia.
Qed.
Lemma deep_gap ka i c v :
 3<=ka -> S i<=i0K ka -> c<=4 ->
 (64*p4 (baseE ka)<=Z.of_nat v)%Z ->
 (startCost ka<=Z.of_nat v /\ 32*p4 (baseE ka)<=Z.of_nat (gap4 ka i v c))%Z.
Proof.
 intros H J C V.
 pose proof (compare_p4 (S (S (PbK ka))) (baseE ka) ltac:(unfold baseE,PbK;lia)).
 fold (startCost ka) in H0. pose proof (four_pos (baseE ka)).
 assert (D:(startCost ka<=Z.of_nat v)%Z) by lia.
 pose proof (shift_gap ka i c v H J C D). split;lia.
Qed.
