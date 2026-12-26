From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Two First Paid
 16094811362452911994267
 15659716910002340123153
 [3888648561968788829746;
  970533358648140310626;
  242531753902594831148;
  60626592688143703126;
  15156251612201777036;
  3789038118871400383;
  947257980719324892;
  236814398367621285;
  59203593541145290;
  14800898007113866;
  3700224478142686;
  925056118058433;
  231264029422278;
  57816007349797;
  14454001837086;
  3613500459246;
  903375114808]%Z.
Lemma checked : regT 33 31 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirtyeight_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 33 31 false (lin3v05_end.Wk 34 31) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 34 32 false (lin3v05_end.Wk 35 32) dst.
Proof. intros Start Nx. exact (reg_level 33 31 table src Start Nx checked). Qed.
