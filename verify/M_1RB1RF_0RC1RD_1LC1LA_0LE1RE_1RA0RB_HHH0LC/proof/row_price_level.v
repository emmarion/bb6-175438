(* The first and the last price of a row of regular size. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require size_level landing_residue row_price_bounds.
From L3 Require Import row_visit register_size.
Import row_visit size_level.
Local Open Scope Z_scope.
Definition D02K (ka : nat) : Z := 12 * Z.of_nat (Pnx (PK ka)) + 16.
Definition M2K (ka : nat) : Z := (p4 (Pnx (PK ka)) - (12 * Z.of_nat (Pnx (PK ka)) + 16)) / 4.
Definition lo2K (ka : nat) : Z := 9 * Z.of_nat (Pnx (PK ka)) + 111.
