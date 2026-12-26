From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e577_action.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint wideActions P (f:nat->Z) u q a p z b e w : Prop :=
 match q with
 | 0=>a=b /\ p=e /\ z=w
 | S l=>exists h i v, wideAt P (f u) a p z h i v /\
      wideActions P f (S u) l h i v b e w
 end.
