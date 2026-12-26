From Coq Require Import Arith Lia ZArith NArith List.
From L3 Require Import lin3e41_tow lin3e573_order lin3e9_unit lin3e653_find.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wideMarker d r u :=
 boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2).
