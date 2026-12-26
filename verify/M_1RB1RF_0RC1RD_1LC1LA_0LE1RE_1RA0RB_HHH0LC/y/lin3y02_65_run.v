From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x31_sixtyfive.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require Import lin3y02_65.
Local Open Scope nat_scope.
Theorem sixtyfive_from_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x31_sixtyfive.exit64 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 61 59 false (lin3v05_end.Wk 62 59) dst.
Proof. intros Start Run H. apply (sixtyfive_entry src dst0 Start Run). do 5 eexists. exact H. Qed.
