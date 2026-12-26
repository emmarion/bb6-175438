From BusyCoq Require BB62 TM.
From L3 Require lin3e761_eight_run lin3i22_rear lin3v05_end lin3y02_9 lin3y04_l8 lin3z01_level.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require Import lin3z01_entry8.
Local Open Scope nat_scope.
Theorem blank_eight_entry : exists dst:Q*tape,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 3 1 false (lin3v05_end.Wk 4 1) dst.
Proof.
 destruct lin3e761_eight_run.wide_eight as (r & t & u & T & I & dst & _ & Run & Af & W). exists dst. split;[exact Run|].
 exact (pack_wide 3 4 1 _ _ _ _ _ _ eq_refl (le_n 1) eq_refl eq_refl Af W).
Qed.
Theorem blank_ten_general : exists dst:Q*tape,c0 -[tm]->+ dst /\ lin3i22_rear.nextAt 5 3 false (lin3v05_end.Wk 6 3) dst.
Proof.
 destruct blank_eight_entry as (s & A & N). destruct (lin3y04_l8.eight_from_entry s A N) as (d & B & Out & Hk).
 destruct (lin3y02_9.nine_entry s d A B (lin3z01_level.kid_line _ _ _ _ _ _ Out Hk)) as (e & C & M). exists e. exact (conj (progress_trans _ _ _ _ A C) M).
Qed.
