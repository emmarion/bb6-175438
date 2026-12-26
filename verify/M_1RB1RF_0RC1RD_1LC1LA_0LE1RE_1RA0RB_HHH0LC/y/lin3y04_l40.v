From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_step.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_level lin3y03_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Four First Paid
 257516981799246591908378
 250555470560037441970535
 [62218376991500621275989;
  15528533738370244970075;
  3880508062441517298429;
  970025483010299250064;
  242500025795228432626;
  60624609901942406188;
  15156127691509198318;
  3789030373881940608;
  947257496658324686;
  236814368113821913;
  59203591650283034;
  14800897888934979;
  3700224470756506;
  925056117596797;
  231264029393426;
  57816007347993;
  14454001836973;
  3613500459239]%Z.
Lemma checked : kidT 35 33 3 table=true. Proof. apply lin3ya2_fast0.y03_kid_kidT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem forty_from_entry (src:Q*tape) : let k:=level 36 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 35 33 false (lin3v05_end.Wk 36 33) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v19_hstep.childOutH 36 33 (21+4*q) (3*P+7) (4*PK k+9) (lin3v19_floor.resOf 36) dst /\
  lin3v22_step.handOK 36 33 (21+4*q) (3*P+7) (4*PK k+9).
Proof. intros k q P Start Nx. exact (kid_levelH 35 33 3 table src Start Nx checked). Qed.
