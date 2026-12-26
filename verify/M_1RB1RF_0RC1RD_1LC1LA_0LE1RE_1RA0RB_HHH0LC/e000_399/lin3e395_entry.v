From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e91_chain lin3e197_guard lin3e91_sweep lin3e213_train lin3e395_pieces lin3e216_room lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma bounded_death m p c gd :
 (5<=p)%nat -> (P0K (S (S m)+2)<=p)%nat ->
 Z.of_nat gd=minGap m+(Z.of_N (aO 1 c)-thrD m) ->
 Z.of_N (aO 1 c)<=p4 p -> Z.of_nat gd<=p4 (p+2).
Proof.
 intros L H Eq B.
 pose proof (proj2 (range0 m)) as T. pose proof (threshold_positive m).
 pose proof (p4_Lp (P0K (S (S m)+2))) as F. rewrite fourS in F.
 pose proof (compare_p4 _ _ H). pose proof (linear_p4 p L).
 replace (p+2)%nat with (S (S p)) by lia. rewrite !fourS. lia.
Qed.
Definition ceiling6 := p4 (N.to_nat 16411559+9+2).
Local Opaque p4 minGap thrD.
