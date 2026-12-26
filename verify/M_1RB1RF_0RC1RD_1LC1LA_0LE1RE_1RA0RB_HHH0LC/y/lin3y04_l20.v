From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_level lin3y03_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Two FirstOdd Paid
 234210330557
 227878872969
 [56587284223;
  14123119158;
  3529301519;
  882233034;
  220552485;
  55137758;
  13784414;
  3446100]%Z.
Lemma checked : kidT 15 13 1 table=true. Proof. apply lin3ya2_fast0.y03_kid_kidT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem twenty_from_entry (src:Q*tape) : let k:=level 16 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 15 13 false (lin3v05_end.Wk 16 13) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ 16 13 (19+4*q) (3*P+9) (2*PK k+4) (lin3v19_floor.resOf 16) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ 16 13 (19+4*q) (3*P+9) (2*PK k+4).
Proof. intros k q P Start Nx. exact (kid_level 15 13 1 table src Start Nx checked). Qed.
