From BusyCoq Require Individual62.
From L3 Require lin3e20_zone lin3e41_tow lin3e42_fast lin3e558_quiet lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e572_step lin3e583_lift lin3e583_pass lin3e627_arrive lin3e627_transfer lin3e630_odd lin3e634_gate lin3e634_seed lin3e635_ready lin3e635_stream lin3e636_ports.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows lin3e628_ratio.stableSize.
From L3 Require Import lin3e570_row lin3e570_lift lin3e570_slots lin3e583_pass.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall lin3e615_edit.paidRows lin3e631_shape.evenReady.
From L3 Require Import lin3e627_arrive lin3e635_stream lin3e635_ready lin3e634_gate lin3e572_step lin3e630_odd lin3e634_seed.
Local Open Scope nat_scope.
Local Opaque lin3e617_path.clockAt lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e578_head.rootCall rowIn lin3e634_pass.marked next_input beside emptySlots.
From L3 Require Import lin3e636_ports lin3e627_transfer lin3e20_zone lin3e41_tow lin3e558_quiet lin3e570_lift lin3e570_quiet lin3e570_row lin3e570_slots lin3e583_lift lin3e583_pass lin3e627_arrive.
Local Open Scope nat_scope.
Local Transparent emptySlots.
Lemma odd_transfer depth d r h G z a p t C b w :
 h mod 2=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 transfers depth (Pnx (dP d)) (sentAt d r h G) t C b w ->
 exists s,routeActions (dP d) (rowIn d r) h 3 a p z a p s /\
  transfers (S depth) (dP d) (rowIn d r (h+3)) s C b w.
Proof.
 intros H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (odd_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (Cost:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 exists s. split;[exact (route_include _ _ _ _ _ _ _ _ _ _ W)|].
 rewrite Z0. exact (full_transfer _ d _ _ _ _ _ _ _ _ _ Q (proj1 (price_position d r (h+3) M)) Cost L B V).
Qed.
Theorem stack_transfer i P r z C x t :
 transfers i P r z C x t ->
 forall j D y w, transfers j C x t D y w -> transfers (i+j) P r z D y w.
Proof.
 intro T. induction T;intros j D y last U.
 - exact U.
 - exact (deeper _ _ _ _ _ _ _ _ _ _ _ H (IHT _ _ _ _ U)).
Qed.
Local Transparent beside next_input.
Local Opaque sentAt keptAt.
Lemma enter_child d r h f m n D Q A :
 RegA (dP d) -> nextRow d f -> 3<=h -> h mod 2=1 -> through_age d r h m ->
 flatVisits (dP d) (rowIn d r) (parent_age h m) A ->
 enterVisits n D Q (dP d) (rowIn d r) (parent_age h m) A ->
 enterVisits n (S D) (shiftedDate Q h) (dP f) (rowIn f (next_input d r h)) m (shifted A d r h).
Proof.
 intros R N H M F Flat Enter Rt j t c B (z & T & Start).
 assert (Y:through_age d r h (S j)) by (intros i G;apply F;lia).
 pose proof (Y (S j) ltac:(lia)) as U. replace (h+4*S j) with (h+4*j+4) in U by lia.
 destruct (odd_transfer 0 d r (parent_age h j) _ z false 0 t _ _ _
    (odd_plus _ (phase_odd h j M)) (next_four d r (h+4*j) R (Y j ltac:(lia)) U)
    T (here _ _ t)) as (s & Run & W).
 destruct (Flat Rt (parent_age h j) z c 3 false 0 s ltac:(unfold parent_age;lia) ltac:(lia) Start Run) as (mid & Move & Next).
 destruct (Enter Rt (parent_age h j+3) s mid ltac:(unfold parent_age;lia) Next) as (dst & b & Path & Free & Tr).
 exists dst,b. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Move) Path)|].
 split;[exact Free|]. rewrite <-(child_stream _ _ _ _ _ R N H M Y),(proj1 N).
 replace (S D) with (D+1) by lia. exact (stack_transfer _ _ _ _ _ _ _ Tr 1 _ _ _ W).
Qed.
