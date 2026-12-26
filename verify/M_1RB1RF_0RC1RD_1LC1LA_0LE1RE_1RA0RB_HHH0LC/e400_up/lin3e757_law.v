From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e472_room lin3e584_plan lin3e729_inner lin3e729_law lin3e729_outer lin3e738_frame lin3e738_fund lin3e739_frame lin3e739_merge lin3e757_scan lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep lin3e20_zone lin3e584_plan lin3e472_room lin3e729_outer lin3e729_law lin3e738_frame lin3e729_inner lin3e738_fund lin3e739_frame.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e727_object.scanning runsZ lin3e584_row.profile amount savedP looseSize preservedEdge childExact beforeTwo.
From L3 Require Import lin3e739_merge lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque finalScale atSuffix lin3e739_loose.atRear lin3e626_kind.suffix.
From L3 Require Import lin3e757_scan lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque cappedScan lin3e757_bound.measuredRear lin3e606_gate.LevelInv lin3e684_advance.afterSweep lin3e681_map.outGap lin3e681_map.outDigit finalQ.
Definition RowsBudget :=
 forall r w R mid,c0 -[tm]->+ mid -> pricedEdge 7 true finalQ r w R ->
 preservedEdge 7 0 w R -> childExact 7 w -> beforeTwo 3 (baseRear 7 w R) mid ->
 exists x,mid -[tm]->+ x /\ cappedScan (p4 (altitude 8 2-6)) 4 15 true
   finalScale looseSize (runsZ finalScale (List.tl w) R) x.
