From L3 Require lin3h15_base.
From Coq Require Import Arith NArith ZArith Znumtheory Lia List.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h15_base.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Definition clean ka := 2*first_date ka.
End Line.
