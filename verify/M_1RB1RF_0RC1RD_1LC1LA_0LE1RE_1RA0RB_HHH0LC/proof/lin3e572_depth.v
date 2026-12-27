From L3 Require Import e246_to_i25_sizes e343_to_e695_law.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e41_tow.
Import lin3e41_tow lin3e521_scale lin3e572_step.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Record rowData := rowDataOf { desc : ldat; base : Z; limit : nat; height : nat }.
Definition rowLink i x y :=
 let d:=desc x in
 nextRow d (desc y) /\ base y=nextBase d (base x) /\ height y=dvHeight (dP d) (height x) /\
 rowGuard d (base x) i (limit x) (limit y) (height x).
