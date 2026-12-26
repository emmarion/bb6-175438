From L3 Require lin3e41_tow lin3e570_row lin3e766_roll lin3e775_slot.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e570_row.
From BusyCoq Require Import Individual62 ES_v3.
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
From L3 Require Import lin3e766_roll lin3e775_slot.
Local Open Scope nat_scope.
Local Opaque shortBack.
Definition afterShort d r u m g T :=
 afterPasses d r (S u) (u/2) m (shortBack (dP d) (rowPrice d r u) g T).
