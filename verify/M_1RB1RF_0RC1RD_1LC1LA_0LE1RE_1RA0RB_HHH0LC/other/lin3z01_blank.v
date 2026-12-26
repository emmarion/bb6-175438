From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3y04_l12 lin3z01_thirteen.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require Import lin3z01_level.
Local Open Scope nat_scope.
Local Open Scope bool_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Theorem twelve_fourteen (src:Q*tape) : c0 -[tm]->+ src -> nextAt 7 5 false (Wk 8 5) src -> exists dst,src -[tm]->+ dst /\ nextAt 9 7 false (Wk 10 7) dst.
Proof. intros A N. destruct (lin3y04_l12.twelve_from_entry src A N) as (d & B & Out & Hk). exact (lin3z01_thirteen.thirteen_from_entry src d A B (lin3z01_level.kid_line _ _ _ _ _ _ Out Hk)). Qed.
