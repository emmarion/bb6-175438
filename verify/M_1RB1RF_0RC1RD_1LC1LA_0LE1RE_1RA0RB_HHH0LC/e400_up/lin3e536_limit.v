From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e38_lvk lin3e213_train lin3e216_room lin3e233_mark lin3e233_train lin3e366_train lin3e366_drop lin3e203_ret lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 valueD.
Theorem token_ceiling q p I B :
 let z:=sizeD q p in
 scales3 q p -> Z.of_nat B<=8*p4 q ->
 billD z (valueD p I)<=power z ->
 returnD q p I B<=80*p4 z.
Proof.
 intros z L H D.
 assert (A:(5<=S (S p) /\ S (S p)<=z /\ q<=z)%nat)
   by (unfold z,sizeD,z3;destruct L;lia).
 pose proof (mass_formula (S (S p))) as F.
 pose proof (p4_lin (S (S p)) ltac:(lia)) as M. rewrite <-p4_eq in M.
 pose proof (compare_p4 (S (S p)) z ltac:(lia)).
 pose proof (compare_p4 q z ltac:(lia)).
 pose proof (four_pos z).
 unfold returnD. fold z. unfold billD,power in D.
 rewrite <-p4_eq in D. replace (z+3)%nat with (S (S (S z))) in D by lia.
 rewrite (fourS (S (S z))),(fourS (S z)),fourS in D. rewrite fourS,!Nat2Z.inj_add. lia.
Qed.
