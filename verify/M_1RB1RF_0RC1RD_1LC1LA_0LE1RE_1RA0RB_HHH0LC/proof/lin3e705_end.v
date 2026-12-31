From L3 Require lin3e477_index lin3e478_seed.
From L3 Require Import e137_to_e293_walk.
From Coq Require Import Arith Lia ZArith.
Import lin3e137_cnt.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* The end of a pass over m, on a regular (o=false) or line opening. *)
Definition leftCountO (o:bool) m := if Nat.even (cntA m o) then 2 else 1.
Definition tailOffsetO o m : Z := ((if Nat.even m then 19 else 17)+4*Z.of_nat (leftCountO o m))%Z.
Definition tailSeedO o m := if Nat.even m then 2*leftCountO o m else 2*leftCountO o m-1.
Definition turnsLeftO o m h := (cntA m o-2*h-leftCountO o m)/2.
