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
 16481086835151781882136671
 16035550115842396286114646
 [3981976127456039761663545;
  993826159255695678085015;
  248352515996257107099652;
  62081630912659152004344;
  15520001650894619688283;
  3879975033724313996245;
  969992172256588692600;
  242497943928444199151;
  60624479786132780136;
  15156119559284602651;
  3789029865618114409;
  947257464891838846;
  236814366128416599;
  59203591526195203;
  14800897881179489;
  3700224470271788;
  925056117566502;
  231264029391533;
  57816007347875]%Z.
Lemma checked : regT 38 36 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fortythree_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 38 36 false (lin3v05_end.Wk 39 36) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 39 37 false (lin3v05_end.Wk 40 37) dst.
Proof. intros Start Nx. exact (reg_level 38 36 table src Start Nx checked). Qed.
