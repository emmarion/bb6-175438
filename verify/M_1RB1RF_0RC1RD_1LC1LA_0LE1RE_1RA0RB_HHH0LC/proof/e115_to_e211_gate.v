(* The indices and payment test for a pair. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e94_reg.
From L3 Require Import e89_to_e701_range.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e115_entry.
Import lin3e35_kap lin3e92_inv.
Definition bandR (ka i j : nat) : bool := 12 * Z.of_nat (PK ka) + 16 + 4 * remT ka i j <=? 4 ^ Z.of_nat (PK ka).
End lin3e115_entry.
