From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e41_tow lin3e504_hist lin3e525_plan lin3e540_touch lin3e570_row lin3e669_entry lin3e669_first lin3e669_origin lin3e671_law lin3e672_lean lin3e695_base lin3e696_law lin3e696_room lin3e699_bound lin3e699_close lin3e699_guard lin3e712_rest lin3e716_iter lin3e716_rear lin3e716_rise lin3e716_seed lin3e716_turn lin3e786_fields lin3e787_seed lin3r_rules lin3xi2_seed.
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
From L3 Require Import lin3e695_base lin3e696_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e716_seed lin3e696_room lin3e699_guard lin3e699_bound lin3e699_close lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lastRoom lastTurn rearAfter rootSeed.
From L3 Require Import lin3e716_rise lin3e540_touch lin3e786_fields lin3xi2_seed lin3xi2_seed.
Local Open Scope nat_scope.
Local Opaque seedB.
(* lin3xi2_rear (gen_site.py): lin3e787_visit, bottom a variable *)
Definition lastRearB k U :=
 let '(u,m,base):=seedB k U in
 rearAfter (lowD k 3) (due k 0) u m (S (lastTurn k-u)) base.
Definition lastVisitB n U c :=
 let k:=level n in let q:=lastTurn k in
 exists Y pre T post,onRoot n Y q pre c /\
 walks (upperP k) (atDate k q) pre Y post T /\
 runsZ (upperP k) post T=trailRuns (previousGaps k q) (lastRearB k U).
Local Transparent rearAfter.
Theorem root_visitB n U c :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 7<=k -> rootCase k C -> atRootB n U c ->
 rootRear k q (lastRearB k U) /\ exists mid,c -[tm]->* mid /\ lastVisitB n U mid.
Proof.
 intros k C q K Choice H.
 destruct (place_rootB _ _ _ K H Choice) as (y & Begin & u & m & B & R & z & Eq0 & Seed & Start & Old).
 fold k C in Eq0,Seed.
 set (d:=lowD k 3). set (r:=due k 0).
 pose proof (root_date k K) as F.
 destruct (seed_ready k C u m B K F Seed) as [Range Ready].
 pose proof (room_past k C K F). pose proof (proj1 (turn_spec k K)).
 assert (J:u<q) by (unfold q;lia). set (t:=q-u).
 split.
 { exists u,m,B. split;[exact Seed|]. split;[exact J|]. unfold lastRearB. rewrite Eq0. reflexivity. }
 assert (D:u+t=q) by (unfold t;lia).
 destruct (bottom_ready k K) as [V Rap]. pose proof (root_lined k K) as L.
 destruct (run_kept (onRoot n) d r u m R z y B q t (root_split n)
   (root_walker n K) V Rap L Ready Start Old ltac:(lia))
   as (T & w & mid & Path & At & I).
 destruct (Ready t) as (M & Fit & Force & Digit & Land).
 rewrite D in M,Fit,Force,Digit,Land,At,I.
 destruct (turn_kept _ _ _ _ _ _ _ V Rap L Land I M Fit Force Digit)
   as (Y & pre & T1 & post & Eq & Act & Solid & Out).
 pose proof (root_split n T q w mid Y pre At Eq) as A.
 change (walks (dP d) (rowIn d r q) pre Y post T1) in Act.
 unfold d,r in Act. rewrite bottom_cash in Act by lia. rewrite amount_at in Act.
 exists mid. split;[exact (evstep_trans _ _ _ _ Begin Path)|].
 exists Y,pre,T1,post. split;[exact A|]. split;[exact Act|].
 change (runsZ (upperP k) post T1=trailRuns (previousGaps k q)
      (putRear d r q (savedCount d r u m t) (rearAfter d r u m t B))) in Out.
 unfold lastRearB. fold k. rewrite Eq0. fold q t d r.
 cbn [rearAfter]. rewrite D. exact Out.
Qed.
