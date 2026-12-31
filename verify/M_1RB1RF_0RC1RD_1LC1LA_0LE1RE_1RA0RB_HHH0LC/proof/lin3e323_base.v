From L3 Require lin3e221_loop.
From L3 Require Import d0_to_e18_cycle.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import lin3e20_zone.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma split_trail a b Rt :
 trailRuns (a++b) Rt=trailRuns a (trailRuns b Rt).
Proof. induction a;[reflexivity|]. cbn [app trailRuns]. rewrite IHa. reflexivity. Qed.
