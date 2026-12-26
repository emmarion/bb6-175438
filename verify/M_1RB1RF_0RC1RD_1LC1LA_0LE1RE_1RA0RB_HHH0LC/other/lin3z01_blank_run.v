From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_step lin3y04_l10 lin3y04_l11 lin3y04_l14 lin3y04_l15 lin3y04_l16 lin3z01_entry8_run.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3z01_blank.
Local Open Scope nat_scope.
Local Open Scope bool_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Theorem blank_eleven : exists dst:Q*tape,c0 -[tm]->+ dst /\ nextAt 6 4 false (Wk 7 4) dst.
Proof. destruct lin3z01_entry8_run.blank_ten_general as (s & A & N). destruct (lin3y04_l10.ten_from_entry s A N) as (d & B & M). exists d. exact (conj (progress_trans _ _ _ _ A B) M). Qed.
Theorem blank_twelve : exists dst:Q*tape,c0 -[tm]->+ dst /\ nextAt 7 5 false (Wk 8 5) dst.
Proof. destruct blank_eleven as (s & A & N). destruct (lin3y04_l11.eleven_from_entry s A N) as (d & B & M). exists d. exact (conj (progress_trans _ _ _ _ A B) M). Qed.
Theorem blank_fourteen : exists dst:Q*tape,c0 -[tm]->+ dst /\ nextAt 9 7 false (Wk 10 7) dst.
Proof. destruct blank_twelve as (s & A & N). destruct (twelve_fourteen s A N) as (d & B & M). exists d. exact (conj (progress_trans _ _ _ _ A B) M). Qed.
Theorem blank_fifteen : exists dst:Q*tape,c0 -[tm]->+ dst /\ nextAt 10 8 false (Wk 11 8) dst.
Proof. destruct blank_fourteen as (s & A & N). destruct (lin3y04_l14.fourteen_from_entry s A N) as (d & B & M). exists d. exact (conj (progress_trans _ _ _ _ A B) M). Qed.
Theorem blank_sixteen : exists dst:Q*tape,c0 -[tm]->+ dst /\ nextAt 11 9 false (Wk 12 9) dst.
Proof. destruct blank_fifteen as (s & A & N). destruct (lin3y04_l15.fifteen_from_entry s A N) as (d & B & M). exists d. exact (conj (progress_trans _ _ _ _ A B) M). Qed.
Theorem blank_sixteen_child : let k:=level 12 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 exists dst:Q*tape,c0 -[tm]->+ dst /\ lin3v19_hstep.childOutH 12 9 (19+4*q) (3*P+7) (2*PK k+4) (lin3v19_floor.resOf 12) dst /\ lin3v22_step.handOK 12 9 (19+4*q) (3*P+7) (2*PK k+4).
Proof. intros k q P. destruct blank_sixteen as (s & A & N). destruct (lin3y04_l16.sixteen_from_entry s A N) as (d & B & Out & Hk). exists d. exact (conj (progress_trans _ _ _ _ A B) (conj Out Hk)). Qed.
