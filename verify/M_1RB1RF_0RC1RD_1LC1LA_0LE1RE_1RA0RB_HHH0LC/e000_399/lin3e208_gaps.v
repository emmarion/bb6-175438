From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res lin3e196_balance lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e196_spill lin3e197_turn lin3e197_bounds lin3e93_sweep lin3e205_turn lin3e205_collision lin3e38_lvk lin3e205_fall lin3e204_end lin3e205_pair.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma before_train ka i u c :
 3<=ka -> S i<=i0K ka -> c<=4 ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 (11<=Z.of_nat (gap4 ka i u c)<=1000*p4 (S (P0K ka)))%Z.
Proof.
 intros H J C [D B].
 pose proof (proj2 (turn ka i u 0inf 0inf H ltac:(lia) D)) as A.
 pose proof (fresh_bounds ka i H ltac:(lia)) as F.
 assert (U: (10*p4 (S (P0K ka))-4<=Z.of_nat (g3 ka i u c)<=60*p4 (S (P0K ka)))%Z).
 { unfold g3. unfold slack,costE in *. lia. }
 pose proof (PZ ka H). pose proof (lZ ka H).
 destruct (W0_facts (P0K ka) ltac:(lia)) as (_ & _ & _ & _ & _ & E).
 pose proof (cw0_le (P0K ka) ltac:(lia)).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (first_scale (P0K ka) ltac:(lia)) as K. unfold gap1 in K.
 unfold gap4,spent,gdead. lia.
Qed.
Definition beyondDb ka i x y := Z.to_nat (gdead (S (PbK ka)) (endI ka i x y)).
