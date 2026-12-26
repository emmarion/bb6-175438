From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel FourLean First Paid
 251481427538326749903
 244683076718786564418
 [60760133780762325461;
  15164583728877192350;
  3789558654728044233;
  947290510752245358;
  236816431440652763;
  59203720607365628;
  14800905948739448;
  3700224974494079;
  925056149080392;
  231264031361151;
  57816007470976;
  14454001844660;
  3613500459720;
  903375114837;
  225843778701;
  56460944672]%Z.
Lemma checked : regT 30 28 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirtyfive_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 30 28 false (lin3v05_end.Wk 31 28) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 31 29 false (lin3v05_end.Wk 32 29) dst.
Proof. intros Start Nx. exact (reg_level 30 28 table src Start Nx checked). Qed.
