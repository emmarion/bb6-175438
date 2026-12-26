From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3y02_13.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
Local Open Scope nat_scope.
Theorem thirteen_from_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 8 5 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 9 7 false (lin3v05_end.Wk 10 7) dst.
Proof. exact (lin3y02_13.thirteen_entry src dst0). Qed.
