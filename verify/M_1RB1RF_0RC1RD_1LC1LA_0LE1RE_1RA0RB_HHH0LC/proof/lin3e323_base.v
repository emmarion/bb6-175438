From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e221_to_e308_gate e227_to_e373_lift e237_to_xx0_contact e39_to_w48_pow.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e221_loop.
Import lin3e20_zone.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma split_trail a b Rt :
 trailRuns (a++b) Rt=trailRuns a (trailRuns b Rt).
Proof. induction a;[reflexivity|]. cbn [app trailRuns]. rewrite IHa. reflexivity. Qed.
