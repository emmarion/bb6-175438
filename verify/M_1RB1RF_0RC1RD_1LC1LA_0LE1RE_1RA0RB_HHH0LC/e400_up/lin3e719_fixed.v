From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e41_tow lin3e504_hist lin3e525_plan lin3e570_row lin3e669_entry lin3e669_first lin3e669_origin lin3e671_law lin3e672_lean lin3e695_base lin3e696_room lin3e699_bound lin3e699_close lin3e699_guard lin3e699_pin lin3e700_space lin3e702_case lin3e703_ascent lin3e703_walk lin3e712_rest lin3e716_iter lin3e716_rear lin3e716_rise lin3e716_seed lin3e716_turn lin3e91_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e570_row lin3e672_lean.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_rear lin3e716_turn lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e525_plan lin3e669_origin lin3e669_entry lin3e669_first lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e695_base.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e716_seed lin3e91_chain lin3e696_room lin3e699_guard lin3e699_bound lin3e699_close lin3e699_pin lin3e700_space lin3e702_case lin3e703_ascent lin3e703_walk lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lastRoom lastTurn rearAfter rootSeed.
From L3 Require Import lin3e716_rise.
Local Open Scope nat_scope.
Theorem fixed_rise n q c u m B R z :
 let k:=level n in let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> lowerBand k q -> rootSeed k (rootDate k) u m B ->
 onRoot n R u z c -> kept d r u m R z B ->
 exists dst,c -[tm]->+ dst /\ upWith n q (rearAfter d r u m (S (q-u)) B) dst.
Proof.
 intros k d r K H Seed Start Old. set (C:=rootDate k).
 pose proof (root_date k K) as F.
 destruct (seed_ready k C u m B K F Seed) as [Range Ready].
 pose proof (fourth_date k q K (lower_multiplier _ _ H)) as Q.
 pose proof (room_past k C K F). pose proof (proj1 (turn_spec k K)).
 assert (J:u<q) by lia. set (t:=q-u).
 assert (D:u+t=q) by (unfold t;lia).
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 destruct (run_kept (onRoot n) d r u m R z c B (lastTurn k) t (root_split n)
   (root_walker n K) V Rap L Ready Start Old ltac:(lia))
   as (T & w & mid & Path & At & I).
 destruct (Ready t) as (M & Fit & Force & Digit & Land).
 rewrite D in M,Fit,Force,Digit,Land,At,I.
 destruct (turn_kept _ _ _ _ _ _ _ V Rap L Land I M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 pose proof (root_split n T q w mid Y pre At Eq) as A.
 change (walks (dP d) (rowIn d r q) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 pose proof (room_to_cross n K) as Room. fold k in Room. rewrite Q in Room.
 destruct (walk_lower n (Fb1R (S n)) Y q pre mid T1 post Room (chooses_lift k q K H) A Act)
   as (dst & Run & Arrive).
 exists dst. fold t.
 split;[exact (evstep_progress_trans _ _ _ _ Path Run)|].
 unfold denZ in Arrive. fold k in Arrive. unfold upWith. fold k.
   change (runsZ (upperP k) post T1=trailRuns (previousGaps k q)
      (putRear d r q (savedCount d r u m t) (rearAfter d r u m t B))) in Out.
   rewrite Out in Arrive. cbn [rearAfter]. rewrite D. exact Arrive.
Qed.
