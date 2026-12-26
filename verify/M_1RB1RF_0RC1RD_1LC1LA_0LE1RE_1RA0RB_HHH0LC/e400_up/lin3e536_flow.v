From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3e227_upper lin3e93_sweep.
Local Open Scope Z_scope.
Local Opaque tollL.
Definition narrowSeed C r := 4100<=r-tollL C /\ 8*(r-tollL C)<p4 (PEof C).
