From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e34_tr lin3e227_upper.
Import ListNotations.
Local Open Scope Z_scope.
Definition seedRoom e u :=
 0<=u /\ Z.max 4100 (MRof (dP e) (dM e)+4)<=u-tollL (dP e).
Definition seedRow e u : lst :=
 ([],(6*lin3e0_fastphi.LpF (dP e))%N,Some (Z.to_N (u-tollL (dP e))),None).
Local Opaque MRof tollL seedRow.
