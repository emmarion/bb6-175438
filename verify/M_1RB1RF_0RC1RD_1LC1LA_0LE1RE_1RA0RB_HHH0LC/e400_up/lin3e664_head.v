From Coq Require Import List Arith ZArith NArith Lia.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e573_order lin3e594_prefix lin3e659_bound lin3e20_zone lin3e227_upper lin3e664_solid.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition prefixAt d r u m R w :=
 intact d r u m /\ exists T,
 runsZ (dP d) w R=trailRuns (passGaps d r u m) T.
Definition pays d r u := (tollL (dP d)<=valueAt d r u (wideMarker d r u))%Z.
