(* Token tests for the crossing and the remaining register. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e83_to_e105_model e89_to_e493_accept e89_to_e701_range.
From L3 Require lin3e134_tok lin3e94_reg.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e134_era.
Import lin3e83_law lin3e134_tok.
Definition fullB ka i j := 4 * 2 ^ pK ka <=? 15 * Yq ka i j.
Definition vdT ka i j := if fullB ka i j then None else Some (Klean ka i j).
End lin3e134_era.
