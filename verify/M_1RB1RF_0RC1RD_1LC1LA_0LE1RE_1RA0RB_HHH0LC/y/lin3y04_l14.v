From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Wide First Paid
 57180250
 55634486
 [13815251;
  3448024;
  861642;
  215385;
  53842]%Z.
Lemma checked : regT 9 7 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fourteen_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 9 7 false (lin3v05_end.Wk 10 7) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 10 8 false (lin3v05_end.Wk 11 8) dst.
Proof. intros Start Nx. exact (reg_level 9 7 table src Start Nx checked). Qed.
