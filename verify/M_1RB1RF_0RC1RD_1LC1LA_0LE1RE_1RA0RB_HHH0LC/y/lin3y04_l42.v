From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel ThreeLean First Paid
 4120271708787945470534162
 4008887528960599071528657
 [995494031864009940415883;
  248456539813923919521251;
  62088128999064276774910;
  15520407728164788001083;
  3880000412723654922068;
  969993758431078499059;
  242498043064147173147;
  60624485982111049785;
  15156119946533195031;
  3789029889821150660;
  947257466404528600;
  236814366222959709;
  59203591532104147;
  14800897881548798;
  3700224470294870;
  925056117567944;
  231264029391623;
  57816007347881;
  14454001836966]%Z.
Lemma checked : regT 37 35 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fortytwo_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 37 35 false (lin3v05_end.Wk 38 35) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 38 36 false (lin3v05_end.Wk 39 36) dst.
Proof. intros Start Nx. exact (reg_level 37 35 table src Start Nx checked). Qed.
