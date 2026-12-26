From BusyCoq Require Helper.
From L3 Require lin3c3_marker lin3e359_end lin3e359_return lin3e35_kap lin3e360_open lin3e361_zero lin3e36_res lin3e83_law.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3c3_marker lin3e360_open lin3e83_law lin3e361_zero lin3e359_end lin3e359_return.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition stack8 m Fb R a g b h :=
 let ka:=S m+2 in let p:=P0K ka in
 stackE (PK ka) g b (from_index m Fb 8) [2;Z.to_nat (tok1 ka (i0K ka+a))]
    (mk6 *> trainE (next_size p) h R).
Local Opaque lin3e203_ret.power lin3e93_sweep.p4.
