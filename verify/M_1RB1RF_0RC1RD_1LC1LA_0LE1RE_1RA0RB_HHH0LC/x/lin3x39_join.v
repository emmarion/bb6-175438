From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x39_eightynine lin3y04_l88.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Theorem eightynine_after (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 83 81 false (lin3v05_end.Wk 84 81) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 85 83 false (lin3v05_end.Wk 86 83) dst.
Proof.
 intros Start En. destruct (lin3y04_l88.eightyeight_from_entry src Start En) as (dst0 & Run & Out & Hand).
 refine (lin3x39_eightynine.eightynine_from_entry src dst0 Start Run _). do 5 eexists. exact (conj Out Hand).
Qed.
