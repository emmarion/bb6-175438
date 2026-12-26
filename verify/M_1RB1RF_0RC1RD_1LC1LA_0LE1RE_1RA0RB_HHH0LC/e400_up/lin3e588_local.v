From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e572_depth lin3e579_capital lin3e573_guard lin3e568_cut lin3e550_first lin3e584_plan lin3e585_age lin3e585_schedule lin3e586_orbit lin3e586_seed lin3e588_cost.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma join_ready k y D q z :
 entryDigits k y D q z -> represents (accountAt k z) (planned k y D q z) ->
 ready k z.
Proof.
 intros [C A] H. split;[exact C|]. split;[exact (at_entry k y D q z A)|].
 unfold represents in H. cbv beta iota zeta delta [desc base planned cash] in H. exact H.
Qed.
Lemma ready_root k x y :
 60<=k -> firstPrice k x -> firstThird k x y -> ready k 0.
Proof.
 intros K X Y.
 apply (join_ready k y 0 0 0 (first_entry k x y 0 0 (nextHeight k+3) K X Y (le_n _))).
 rewrite initial_plan. exact (first_rep k x y K X Y).
Qed.
