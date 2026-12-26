From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e565_seed lin3e572_step lin3e576_mixed lin3e577_block lin3e572_depth.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition wideGuard d r i n m p :=
 RegA (dP d) /\ spacing (dP d) p /\ p+6<=PEof (dP d) /\
 loneAdmission d r /\ combinedGate d r /\
 (forall l,l<=m -> widePaid d r l) /\ thirdDate m<=n /\ dvHeight (dP d) p+3<=i.
Definition wideLink i x y :=
 let d:=desc x in
 nextRow d (desc y) /\ base y=nextBase d (base x) /\ height y=dvHeight (dP d) (height x) /\
 wideGuard d (base x) i (limit x) (limit y) (height x).
