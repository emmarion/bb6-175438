From L3 Require lin3e502_date.
From Coq Require Import Arith NArith ZArith Znumtheory Lia List.
From L3 Require Import lin3e502_date.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Definition clean ka := 2*first_date ka.
