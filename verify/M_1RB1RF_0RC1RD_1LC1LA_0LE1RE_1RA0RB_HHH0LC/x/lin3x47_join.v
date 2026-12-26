From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x46_join lin3x47_onehundredthree.
From Coq Require Import Arith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Local Open Scope nat_scope.
Theorem onehundredthree_after (src:Q*tape) :
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 95 93 false (lin3v05_end.Wk 96 93) src -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 99 97 false (lin3v05_end.Wk 100 97) dst.
Proof.
 intros Start Nx. destruct (lin3x46_join.onehundredtwo_after src Start Nx) as (d & Run & En).
 destruct (lin3x47_onehundredthree.onehundredthree_from_entry d (progress_trans _ _ _ _ Start Run) En) as (e & Run2 & Ex).
 exists e. exact (conj (progress_trans _ _ _ _ Run Run2) Ex).
Qed.
