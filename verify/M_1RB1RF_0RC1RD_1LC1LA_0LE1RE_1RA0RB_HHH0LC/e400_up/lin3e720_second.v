From L3 Require lin3e20_zone lin3e34_tr lin3e41_tow lin3e437_six lin3e552_start lin3e554_source lin3e558_quiet lin3e594_prefix lin3e653_start lin3e659_bound lin3e668_law lin3e716_iter.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e594_prefix lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e437_six lin3e554_source lin3e558_quiet lin3e668_law lin3e552_start lin3e653_start.
Local Open Scope nat_scope.
Local Opaque lin3e544_head.rootShape lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3e546_gate.rootLimit.
Local Open Scope nat_scope.
Local Opaque horizonX finalCall rearAfter.
Definition startTwo k B :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 exists G a b T,2*(x/2)+spare a=x /\
 stocked (dP d) (dM d) [lvOf (dP d) (saved d r x (x/2),G,a,b)] /\
 B=trailRuns [G] (runsA (dP d) a (runsB (dP d) b T)).
Definition secondTail k C B :=
 let m:=finalCall C in let x:=horizonX k in let d:=secondD k in let r:=initialUpper k in
 trailRuns (passGaps d r (S m) (wideMarker d r m))
  (rearAfter d r x (x/2) (S (m-x)) B).
Local Open Scope nat_scope.
Local Transparent rearAfter.
