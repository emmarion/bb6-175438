From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition xdy (y : ps) : nat := match y with lin3k_phi.pA => 1%nat | _ => 0%nat end.
