From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_step.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y04_num lin3y04_level lin3y04_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Two First Paid
 914884098
 890151843
 [221044075;
  55168431;
  13786331;
  3446219;
  861530;
  215378]%Z.
Lemma checked : kidT 11 9 3 table=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem sixteen_from_entry (src:Q*tape) : let k:=level 12 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 11 9 false (lin3v05_end.Wk 12 9) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v19_hstep.childOutH 12 9 (19+4*q) (3*P+7) (2*PK k+4) (lin3v19_floor.resOf 12) dst /\
  lin3v22_step.handOK 12 9 (19+4*q) (3*P+7) (2*PK k+4).
Proof. intros k q P Start Nx. exact (kid_levelH 11 9 3 table src Start Nx checked). Qed.
