From Coq Require Import ZArith Lia Arith List.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma residue_diff x y m :
 0<m -> x mod m=y mod m -> exists q,x=y+q*m.
Proof.
 intros H M. exists (x/m-y/m).
 pose proof (Z.div_mod x m ltac:(lia)). pose proof (Z.div_mod y m ltac:(lia)). nia.
Qed.
