From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_low lin3v23_unpaid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_level lin3y03_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Two First Low2
 59957844624114
 58336991481486
 [14486344762026;
  3615518505302;
  903501189879;
  225851657566;
  56461437088;
  14115266941;
  3528810962;
  882202377;
  220550569;
  55137638]%Z.
Lemma checked : kidT 19 17 2 table=true. Proof. apply lin3ya2_fast0.y03_kid_kidT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem twentyfour_from_entry (src:Q*tape) : let k:=level 20 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 19 17 false (lin3v05_end.Wk 20 17) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU 20 17 (19+4*q) (2*P+6) (2*PK k+4) (lin3v19_floor.resOf 20) dst /\
  lin3v23_low.handOKR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU 20 17 (19+4*q) (2*P+6) (2*PK k+4).
Proof. intros k q P Start Nx. exact (kid_level 19 17 2 table src Start Nx checked). Qed.
