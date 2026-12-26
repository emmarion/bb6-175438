From L3 Require lin3e20_zone lin3e41_tow lin3e584_row lin3e766_rows lin3e767_back.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e584_row.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque profile lin3e584_plan.amount lin3e634_seed.next_input lin3e695_turn.firstTest lin3e637_depth.finalPrice lin3e637_depth.deepState.
Local Open Scope nat_scope.
Local Opaque lin3e766_roll.retryTest lin3e766_view.retryRow lin3e766_view.retryParent.
Local Open Scope nat_scope.
Local Opaque lin3e550_first.firstPrice lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.present lin3e638_launch.phaseStart lin3e653_site.update lin3e626_kind.suffix lin3e763_chain.windowRows lin3e636_base.visitDate lin3e570_row.rowIn lin3e636_base.clockState lin3e729_inner.beforeTwo lin3e766_upper.nextRuns.
From L3 Require Import lin3e766_rows lin3e767_back.
Local Open Scope nat_scope.
Local Opaque lin3e767_four.thirdStart aboveRuns.
Definition aboveSaved k z a w R :=
 aboveRuns k z (shiftRuns k z a (runsZ (dP (profile k (S z+a))) w R)).
