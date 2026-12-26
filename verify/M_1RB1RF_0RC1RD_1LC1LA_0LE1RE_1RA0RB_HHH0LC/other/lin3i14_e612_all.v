From L3 Require lin3e612_all lin3h102_rows.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.bigToken lin3e224_rear.carryData lin3e41_tow.zoneT.
From L3 Require Import lin3e612_all.
Local Open Scope nat_scope.
Definition exitRear (bare:bool) j e rho :=
 if bare then lin3h102_rows.iceRear (j-1) e rho else lin3e612_all.exitRear false j e rho.
