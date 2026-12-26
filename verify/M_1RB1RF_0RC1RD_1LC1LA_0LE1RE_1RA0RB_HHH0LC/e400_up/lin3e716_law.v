From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e702_case lin3e705_end lin3e710_exact lin3e710_pass lin3e712_rest lin3e712_view lin3e714_law lin3e715_walk lin3e716_rise lin3e91_chain lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e91_chain lin3e702_case lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
From L3 Require Import lin3e716_rise lin3e705_end lin3e710_exact lin3e710_pass lin3e712_view lin3e714_law lin3e715_walk.
Local Open Scope nat_scope.
Theorem sweep_with n q T c :
 let k:=level n in 7<=k -> lowerBand k q -> Nat.even (S n)=true ->
 leftCount (S n)=1 -> upWith n q T c ->
 exists dst,c -[tm]->+ dst /\ joinedSweep n q T dst.
Proof.
 intros k K H E L A.
 destruct (keep_rear n q c (trailRuns (previousGaps k q) T) K H A)
   as (X & u & Y & Start).
 set (R:=lastObject k q (trailRuns (previousGaps k q) T)).
 change (readyWith n (Fb1R (S n)) q (externalGap k q) (trailRuns [] R) u) in Start.
 rewrite <-(proj1 (no_prefix k q K H)) in Start.
 destruct (trail_to_head n q R u K H E L (proj1 X) Start) as (mid & U & D).
 destruct (through_unit n q T mid K H X (read_to_high n q T mid K H D)) as (v & V & End).
 destruct (through_previous n q T v K H End) as (dst & W & Finish).
 exists dst. split;[|exact Finish].
 exact (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Y U) (evstep_trans _ _ _ _ V W)).
Qed.
