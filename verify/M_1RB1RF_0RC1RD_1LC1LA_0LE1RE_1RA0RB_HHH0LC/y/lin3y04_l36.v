From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_low lin3v23_rows.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_level lin3y03_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Full First Tight
 1005925710153306999635
 978732306875146257691
 [243040535123049301855;
  60658334915508769411;
  15158234618912176943;
  3789162043008981442;
  947265725762611061;
  236814882429462521;
  59203623794957802;
  14800899897976327;
  3700224596321577;
  925056125444613;
  231264029883915;
  57816007378649;
  14454001838889;
  3613500459359;
  903375114815;
  225843778700]%Z.
Lemma checked : kidT 31 29 3 table=true. Proof. apply lin3ya2_fast0.y03_kid_kidT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirtysix_from_entry (src:Q*tape) : let k:=level 32 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 31 29 false (lin3v05_end.Wk 32 29) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS 32 29 (20+4*q) (3*P+7) (3*PK k+8) (lin3v19_floor.resOf 32) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS 32 29 (20+4*q) (3*P+7) (3*PK k+8).
Proof. intros k q P Start Nx. exact (kid_level 31 29 3 table src Start Nx checked). Qed.
