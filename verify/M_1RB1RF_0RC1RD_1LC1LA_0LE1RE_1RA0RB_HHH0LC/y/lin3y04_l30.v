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
 245587331580397210
 238948317108189999
 [59336068145275705;
  14809163797731630;
  3700740873757852;
  925088389406486;
  231266046328759;
  57816133405627;
  14454009715562;
  3613500951651;
  903375145583;
  225843780623;
  56460944792;
  14115236173;
  3528809039]%Z.
Lemma checked : regT 25 23 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirty_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 25 23 false (lin3v05_end.Wk 26 23) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 26 24 false (lin3v05_end.Wk 27 24) dst.
Proof. intros Start Nx. exact (reg_level 25 23 table src Start Nx checked). Qed.
