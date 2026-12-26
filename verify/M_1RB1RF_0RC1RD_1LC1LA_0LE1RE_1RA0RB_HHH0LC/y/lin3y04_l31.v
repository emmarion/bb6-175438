From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Full Mid Paid
 982349326321588860
 955793268432760011
 [237344272581102830;
  59236655190926529;
  14802963495031419;
  3700353557625955;
  925064185315046;
  231264533622518;
  57816038862260;
  14454003806614;
  3613500582342;
  903375122501;
  225843779180;
  56460944702;
  14115236167]%Z.
Lemma checked : regT 26 24 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirtyone_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 26 24 false (lin3v05_end.Wk 27 24) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 27 25 false (lin3v05_end.Wk 28 25) dst.
Proof. intros Start Nx. exact (reg_level 26 24 table src Start Nx checked). Qed.
