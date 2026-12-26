From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e318_three lin3e39_inst lin3e41_tow lin3e570_row lin3e594_prefix lin3e664_prefix lin3e665_align lin3e666_tail lin3e674_clock lin3e695_drop lin3e695_edge lin3e695_turn lin3e716_iter lin3e729_caller lin3e729_slots lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e318_three lin3e570_row lin3e594_prefix lin3e664_prefix lin3e666_tail lin3e674_clock lin3e695_drop lin3e695_turn.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e665_align lin3e716_iter lin3e695_edge.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e668_law.finalCall rearAfter.
From L3 Require Import lin3e729_caller.
Local Open Scope nat_scope.
Local Opaque returnFields.
From L3 Require Import lin3e729_slots.
Local Open Scope nat_scope.
Definition wrapRow d r u m T :=
 trailRuns (passGaps d r m (savedCount d r u (u/2) (m-u)))
   (rearAfter d r u (u/2) (m-u) (oldSlots d r u T)).
Definition readyRow d r i u m :=
 u<m -> viable d r /\ dlam d=lamT i /\ rapid d /\ durable d r u /\
 linedUp d /\ markedFrom d r u.
Theorem roll_row A d r i u m R z c w :
 flexible (dP d) A -> walkingVisits (dP d) (rowIn d r) m A ->
 u<=m -> readyRow d r i u m -> firstTest d r i m u ->
 A R u z c -> returnedRow d r u z w ->
 exists dst,c -[tm]->* dst /\
 A (wrapRow d r u m (runsZ (Pnx (dP d)) w R)) m [] dst.
Proof.
 intros Flex Walk U Ready Pay Start Row.
 set (B:=oldSlots d r u (runsZ (Pnx (dP d)) w R)).
 pose proof (keep_slots d r u R z w Row) as Keep. fold B in Keep.
 unfold wrapRow. fold B.
 destruct (Nat.eq_dec u m) as [->|N].
 - exists c. split;[apply evstep_refl|]. rewrite Nat.sub_diag.
   exact (Flex _ _ _ _ _ [] Start (proj2 Keep)).
 - destruct (Ready ltac:(lia)) as (V & L & Rap & Long & Line & Dig).
   pose proof (proj2 (first_iff d r u V Rap) (Pay ltac:(lia))) as Fit.
   pose proof (keep_later d r u (u/2) i V L Rap Long
     ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)
     Fit (forced_fit _ _ _ Rap Fit) Dig) as Next.
   destruct (run_kept A d r u (u/2) R z c B m (m-u) Flex Walk V Rap Line Next Start Keep ltac:(lia))
     as (T & post & dst & Run & End & I).
   replace (u+(m-u)) with m in End,I by lia.
   exists dst. exact (conj Run (Flex _ _ _ _ _ [] End (proj2 I))).
Qed.
