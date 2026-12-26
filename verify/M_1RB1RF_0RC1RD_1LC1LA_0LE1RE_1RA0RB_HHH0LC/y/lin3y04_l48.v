From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_level lin3y03_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Four Extra Paid
 16876632919195424647307958839
 16420403318622613796981404189
 [4077543554514984715943474288;
  1017677987077832374359058669;
  254312976380167277670047127;
  63571590054562971652451996;
  15892481690516090560805574;
  3973094434533697532158560;
  993271984390746821225813;
  248317894582726859934143;
  62079467300999966863322;
  15519866428707433117906;
  3879966582392949158660;
  969991644049242981979;
  242497910915498601455;
  60624477722823891362;
  15156119430327800400;
  3789029857558314320;
  947257464388101341;
  236814366096933005;
  59203591524227478;
  14800897881056506;
  3700224470264101;
  925056117566021]%Z.
Lemma checked : kidT 43 41 1 table=true. Proof. apply lin3ya2_fast0.y03_kid_kidT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fortyeight_from_entry (src:Q*tape) : let k:=level 44 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 43 41 false (lin3v05_end.Wk 44 41) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ 44 41 (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf 44) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ 44 41 (21+4*q) (3*P+9) (4*PK k+9).
Proof. intros k q P Start Nx. exact (kid_level 43 41 1 table src Start Nx checked). Qed.
