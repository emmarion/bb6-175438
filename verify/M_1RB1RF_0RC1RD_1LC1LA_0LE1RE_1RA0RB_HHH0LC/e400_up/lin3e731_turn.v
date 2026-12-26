From L3 Require lin3e41_tow lin3e729_caller lin3e731_word.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e729_caller lin3e731_word.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e657_gap.gapAt lin3e227_upper.tollL returnFields.
Definition slotItems d r u xs :=
 let '(_,g,a,b):=returnFields d r u in addRow (dP d) [g] a b xs.
