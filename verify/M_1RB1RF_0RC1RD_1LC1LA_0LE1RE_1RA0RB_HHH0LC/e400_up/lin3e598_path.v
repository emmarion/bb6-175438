From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e41_tow lin3e521_scale lin3e573_guard lin3e584_row lin3e597_link.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma entry_spacing k : 7<=k -> spacing (dP (profile k 0)) (nextHeight k).
Proof.
 intro K. exact (proj2 (proj2 (spacing_step _ _ (proj1 (space_third k K)))) (third_spare k)).
Qed.
