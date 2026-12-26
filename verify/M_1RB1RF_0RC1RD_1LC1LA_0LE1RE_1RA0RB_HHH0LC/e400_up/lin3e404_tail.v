From L3 Require lin3e395_band lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e96_ind.Lres.
Local Opaque lin3e96_ind.nnL lin3e94_trunc.TrS.
From L3 Require Import lin3e395_band lin3e93_sweep.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition sweep_value m fb P total :=
 (initial_width m fb+total+p4 (S P)-4*Z.of_nat P-1)%Z.
