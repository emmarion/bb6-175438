From L3 Require lin3e20_zone lin3e41_tow lin3e525_tick lin3e570_row lin3e766_roll lin3e768_pass.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e525_tick lin3e570_row.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_upper.tollL lin3e9_unit.KR lin3e573_order.valueAt lin3e594_prefix.passGaps rowIn lin3e9_unit.AP.
Local Open Scope nat_scope.
Local Opaque rowPrice.
From L3 Require Import lin3e766_roll lin3e768_pass.
Local Open Scope nat_scope.
Local Opaque backGap placed further.
Definition carryTail P x g gf :=
 ([backGap P x g],@None N,@None N)::placed (Pnx P) (further P x g gf).
Definition afterBoth d r u m g gf T :=
 let P:=dP d in
 afterPasses d r (S u) (u/2) m (runsZ P (carryTail P (rowPrice d r u) g gf) T).
