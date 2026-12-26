From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e35_kap lin3e269_low lin3e267_law.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition suffixHit i : Z :=
 match i with O=>19%Z | 1=>27%Z | 2=>43%Z | _=>11%Z end.
Lemma target_digit k i : ((5*target k i+19) mod 64=suffixHit i)%Z.
Proof.
 destruct i as [|[|[|i]]].
 - cbn [target suffixHit]. symmetry. apply (Z.mod_unique _ _ (100*(5*Z.of_N (lK k)+2))).
   + left;lia.
   + ring.
 - cbn [target suffixHit]. symmetry. apply (Z.mod_unique _ _ (1000*(5*Z.of_N (lK k)+2)+3)).
   + left;lia.
   + ring.
 - cbn [target suffixHit]. symmetry. apply (Z.mod_unique _ _ (10000*(5*Z.of_N (lK k)+2)+34)).
   + left;lia.
   + ring.
 - destruct (target_suffix k (S (S (S i))) ltac:(lia)) as [v V].
   rewrite V. symmetry. apply (Z.mod_unique _ _ (5*v+2));[left;cbn;lia|cbn [suffixHit];ring].
Qed.
