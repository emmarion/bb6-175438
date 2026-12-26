From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e233_mark lin3e233_middle lin3e366_train lin3e401_scale lin3e402_end lin3e403_walk lin3e605_rear lin3e605_split lin3e610_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem marker_frozen u q e b src left a dst :
 let p:=farSize false u in let z:=sizeD q (e-2) in let y:=p+S z in
 scales3 q (e-2) -> far_scale z p -> b mod 4<>1 ->
 keptLeaf false u q e b src left a dst ->
 exists v, dst=frozen y left (S v) /\ 1<=v /\ (p4 (S y)<=Z.of_nat v)%Z.
Proof.
 intros p z y Scale Size M (j & Mid & _ & Out).
 change (paid_out q e p (atOdd q (fst a) (snd a)) b j left dst) in Out.
 unfold paid_out in Out. cbv zeta in Out. fold z y in Out.
 rewrite (proj2 (Nat.eqb_neq _ _) M) in Out.
 pose proof (tail_top z p _ (proj1 Size) (cross_top _ _ _ b Scale Mid)
   ltac:(rewrite crossed_residue;exact M)) as T.
 destruct (freeze_price y _ _ _ _ ltac:(unfold y;destruct Size;lia) T Out)
    as ([|v] & E & A & B);[lia|]. exists v. split;[exact E|]. split;lia.
Qed.
