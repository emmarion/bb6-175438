From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Two Low Paid
 14989461156024
 14584247870367
 [3621586190504;
  903879626323;
  225875297467;
  56462914389;
  14115359269;
  3528816733;
  882202738;
  220550592;
  55137640]%Z.
Lemma checked : regT 18 16 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem twentythree_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 18 16 false (lin3v05_end.Wk 19 16) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 19 17 false (lin3v05_end.Wk 20 17) dst.
Proof. intros Start Nx. exact (reg_level 18 16 table src Start Nx checked). Qed.
