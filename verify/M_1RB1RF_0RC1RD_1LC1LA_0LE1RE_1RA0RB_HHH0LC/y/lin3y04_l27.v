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
 3837302055943700
 3733567454815463
 [927126064769929;
  231393184339553;
  57824076152463;
  14454506084473;
  3613531973883;
  903377084459;
  225843901802;
  56460952366;
  14115236646;
  3528809069;
  882202259]%Z.
Lemma checked : regT 22 20 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem twentyseven_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 22 20 false (lin3v05_end.Wk 23 20) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 23 21 false (lin3v05_end.Wk 24 21) dst.
Proof. intros Start Nx. exact (reg_level 22 20 table src Start Nx checked). Qed.
