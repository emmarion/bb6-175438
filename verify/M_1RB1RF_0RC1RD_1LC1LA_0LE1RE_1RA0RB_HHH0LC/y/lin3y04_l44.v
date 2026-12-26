From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_level lin3y03_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel One First Tight
 65924347340607127528546707
 64142200463369585144458604
 [15927904509824159046654192;
  3975304637022782712340069;
  993410063985028428398618;
  248326523650636608017387;
  62080006603578478753143;
  15519900134897255984991;
  3879968689026354770410;
  969991775713776796614;
  242497919144531120556;
  60624478237138410613;
  15156119462472457648;
  3789029859567355395;
  947257464513666408;
  236814366104780822;
  59203591524717967;
  14800897881087162;
  3700224470266017;
  925056117566141;
  231264029391510;
  57816007347873]%Z.
Lemma checked : kidT 39 37 0 table=true. Proof. apply lin3ya2_fast0.y03_kid_kidT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fortyfour_from_entry (src:Q*tape) : let k:=level 40 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 39 37 false (lin3v05_end.Wk 40 37) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ 40 37 (18+4*q) (3*P+9) (PK k+4) (lin3v19_floor.resOf 40) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ 40 37 (18+4*q) (3*P+9) (PK k+4).
Proof. intros k q P Start Nx. exact (kid_level 39 37 0 table src Start Nx checked). Qed.
