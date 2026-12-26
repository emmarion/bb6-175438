From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e521_scale lin3e572_step.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Record rowData := rowDataOf { desc : ldat; base : Z; limit : nat; height : nat }.
Definition rowLink i x y :=
 let d:=desc x in
 nextRow d (desc y) /\ base y=nextBase d (base x) /\ height y=dvHeight (dP d) (height x) /\
 rowGuard d (base x) i (limit x) (limit y) (height x).
