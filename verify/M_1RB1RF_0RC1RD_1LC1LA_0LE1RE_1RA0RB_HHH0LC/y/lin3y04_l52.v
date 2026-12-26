From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_level lin3y03_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Four Low Paid
 4320418027314028709710837464825
 4203623249567389132027239474193
 [1043851149955836087281529418714;
  260525564691925087835919020198;
  65104121953322823083532065324;
  16274327053968120743027711812;
  4068475312772119183566227832;
  1017112175240626568232592266;
  254277628004031186233809129;
  63569381013178076143141577;
  15892343629055991517011289;
  3973085805749102878184711;
  993271445092594984617755;
  248317860876606203387634;
  62079465194367641973453;
  15519866297042916189543;
  3879966574163916903407;
  969991643534928466851;
  242497910883353944273;
  60624477720814850288;
  15156119430202235333;
  3789029857550466503;
  947257464387610853;
  236814366096902350;
  59203591524225562;
  14800897881056387]%Z.
Lemma checked : kidT 47 45 1 table=true. Proof. apply lin3ya2_fast0.y03_kid_kidT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fiftytwo_from_entry (src:Q*tape) : let k:=level 48 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 47 45 false (lin3v05_end.Wk 48 45) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ 48 45 (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf 48) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ 48 45 (21+4*q) (3*P+9) (4*PK k+9).
Proof. intros k q P Start Nx. exact (kid_level 47 45 1 table src Start Nx checked). Qed.
