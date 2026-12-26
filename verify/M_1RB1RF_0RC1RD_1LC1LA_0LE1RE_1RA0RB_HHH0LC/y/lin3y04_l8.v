From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_step.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y04_num lin3y04_level lin3y04_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Four First Tie4
 13954
 13578
 [3369;
  838;
  207]%Z.
Lemma checked : kidT 3 1 2 table=true. Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem eight_from_entry (src:Q*tape) : let k:=level 4 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 3 1 false (lin3v05_end.Wk 4 1) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v19_hstep.childOutH 4 1 (21+4*q) (2*P+6) (4*PK k+9) (lin3v19_floor.resOf 4) dst /\
  lin3v22_step.handOK 4 1 (21+4*q) (2*P+6) (4*PK k+9).
Proof. intros k q P Start Nx. exact (kid_levelH 3 1 2 table src Start Nx checked). Qed.
