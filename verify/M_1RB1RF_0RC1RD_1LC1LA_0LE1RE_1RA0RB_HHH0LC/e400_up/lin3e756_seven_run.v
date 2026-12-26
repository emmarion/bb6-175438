From L3 Require lin3e472_room lin3e618_instance lin3e756_seven lin3e756_step lin3e756_wide.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e606_gate.LevelInv lin3e584_plan.altitude lin3e93_sweep.p4 lin3e605_dispatch.inRange lin3e686_select.startDepth lin3e643_bridge.at_frame lin3e689_law.occupiedAt lin3e694_law.driveReturn.
Local Open Scope nat_scope.
Local Opaque lin3e626_kind.suffix lin3e740_train.trainRoom lin3e740_train.endSize lin3e741_train.bareEnd lin3e684_advance.afterSweep lin3e681_scale.leafAt.
From L3 Require Import lin3e756_wide.
Local Open Scope nat_scope.
Local Opaque lin3e729_inner.beforeTwo lin3e653_site.selected lin3e654_focus.pinned lin3e655_edge.lastTail lin3e682_model.cutoff lin3e682_law.atCutoff.
From L3 Require Import lin3e472_room lin3e618_instance lin3e756_step.
Local Open Scope nat_scope.
Local Opaque finalQ lin3e729_outer.baseRear lin3e738_frame.childExact lin3e729_law.preservedEdge lin3e739_frame.pricedEdge lin3e739_last.rearKind lin3e739_last.rearWidth lin3e739_last.rearDigit lin3e739_merge.finalScale lin3e739_merge.atSuffix lin3e741_ready.eightBand lin3e741_law.asFrozen.
From L3 Require Import lin3e756_seven.
Theorem actual_step :
 exists g r src, Wide 3 true finalQ g r 0 Outer src /\
 advanced 3 true finalQ g r 0 Outer src (sizes8 r).
Proof.
 destruct from_train as (T & I & start & g & src & last & _ & _ & _ & _ & H & Range & _).
 pose proof (conj H (proj1 (outer_band 7 true finalQ g (le_n 7)) Range)) as W.
 exists g. eexists. exists src. split;[exact W|].
 exact (proj2 (wide_step 3 true finalQ g _ 0 Outer src _ _ W (rows7 _ _) (ending7 _))).
Qed.
