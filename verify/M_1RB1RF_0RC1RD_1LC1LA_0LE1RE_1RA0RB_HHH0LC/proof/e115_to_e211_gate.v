(* The indices and payment test for a pair. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e21_to_e196_balance e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e78_to_e89_e83 e83_to_e105_model e89_to_e493_accept
 e89_to_e701_range.
From L3 Require lin3e94_reg.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e115_entry.
Import lin3b1_jump lin3e35_kap lin3e36_res lin3e36_resK lin3e89_climb lin3e92_inv.
Definition bandR (ka i j : nat) : bool := 12 * Z.of_nat (PK ka) + 16 + 4 * remT ka i j <=? 4 ^ Z.of_nat (PK ka).
End lin3e115_entry.
