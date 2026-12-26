From L3 Require lin3d25_comp lin3d27_death.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e16_child.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Section Carry.
Variable P : nat.
Variables (K UK : Z).
Variable cc : nat.
Let q := S P.
Let PE := (2 * q + 2)%nat.
Let P0 := (2 * P + 3)%nat.
Let P' := (2 * P0 + 3)%nat.
Let A := 128 * 4 ^ Z.of_nat P.
Let F := FF P0.
Definition CD : Z := 22 * F ^ 2 - 120 * (Z.of_nat P0 + 3) * (F + 1) - 127.
Definition U16' : Z := lin3d25_comp.Uout P0 + lin3d27_death.Kd P0 + 4.
End Carry.
