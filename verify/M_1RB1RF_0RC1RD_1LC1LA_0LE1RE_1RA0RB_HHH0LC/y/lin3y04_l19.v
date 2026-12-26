From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require Import lin3y04_num lin3y04_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Wide Void Paid
 58552582634
 56969718238
 [14146821053;
  3530779787;
  882325377;
  220558256;
  55138119;
  13784437;
  3446101;
  861522]%Z.
Lemma checked : regT 14 12 table=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem nineteen_step (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 14 12 false (lin3v05_end.Wk 15 12) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 15 13 false (lin3v05_end.Wk 16 13) dst.
Proof. intros Start Nx. exact (reg_level 14 12 table src Start Nx checked). Qed.
