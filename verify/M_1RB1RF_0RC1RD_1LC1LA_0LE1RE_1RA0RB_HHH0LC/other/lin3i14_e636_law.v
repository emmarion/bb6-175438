From L3 Require lin3e41_tow lin3e42_fast lin3e570_row lin3e572_step lin3e634_seed lin3e635_stream lin3e636_arrive lin3e636_flat lin3e636_ports lin3i14_e636_dual lin3i14_e636_ports.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e42_fast.
Local Open Scope nat_scope.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e635_stream lin3e572_step lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked next_input beside lin3e570_lift.emptySlots.
From L3 Require Import lin3e636_ports lin3i14_e636_ports lin3e636_arrive lin3i14_e636_dual lin3e636_flat.
Local Open Scope nat_scope.
Theorem visits_deeper n D Q A d r h f m :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h m ->
 visits n D Q (dP d) (rowIn d r) (parent_age h m) A ->
 visits n (S D) (shiftedDate Q h) (dP f) (rowIn f (next_input d r h)) m (shifted A d r h).
Proof.
 intros R N H M F (Flat & Short & Mark & Enter).
 split;[exact (flat_child _ _ _ _ _ _ R N H M F Flat)|].
 split;[exact (short_child _ _ _ _ _ _ R N H M F Flat Short)|].
 split;[exact (marker_child _ _ _ _ _ _ R N H M F Flat Mark)|].
 exact (enter_child _ _ _ _ _ _ _ _ _ R N H M F Flat Enter).
Qed.
