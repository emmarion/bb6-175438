From L3 Require Import d31_to_e16_pi e17_to_f74_low.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e9_unit.KR lin3e16_child.FF lin3r13_psi.psi.
Definition fresh y : list lev := [([N.of_nat (y-2)],None,None)].
