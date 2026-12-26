From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Full First Odd2
 959325513985920
 933391863703862
 [231781516192479;
  57848296084886;
  14456019038113;
  3613626521116;
  903382993468;
  225844271112;
  56460975448;
  14115238089;
  3528809159;
  882202265;
  220550562]%Z.
Lemma checked : regT 21 19 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem twentysix_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 21 19 false (lin3v05_end.Wk 22 19) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 22 20 false (lin3v05_end.Wk 23 20) dst.
Proof. intros Start Nx. exact (reg_level 21 19 table src Start Nx checked). Qed.
