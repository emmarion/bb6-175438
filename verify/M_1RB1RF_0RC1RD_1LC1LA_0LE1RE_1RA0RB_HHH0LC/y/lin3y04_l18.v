From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Full First Paid
 14638145654
 14242429556
 [3536705261;
  882694944;
  220581342;
  55139561;
  13784527;
  3446107;
  861523]%Z.
Lemma checked : regT 13 11 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem eighteen_step (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 13 11 false (lin3v05_end.Wk 14 11) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 14 12 false (lin3v05_end.Wk 15 12) dst.
Proof. intros Start Nx. exact (reg_level 13 11 table src Start Nx checked). Qed.
