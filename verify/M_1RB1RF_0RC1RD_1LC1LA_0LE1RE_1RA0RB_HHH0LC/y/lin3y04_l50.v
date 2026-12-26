From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel ThreeLean First Paid
 270026126707126794356927341544
 262726453097961820751702467131
 [65240696872239755455095588666;
  16282847793245317989744938759;
  4069007622082676442720754079;
  1017145440873007546439231985;
  254279707048257448972889236;
  63569510952539160514537013;
  15892351750251949139613067;
  3973086313323629758946345;
  993271476815999469813202;
  248317862859318929886541;
  62079465318287186538606;
  15519866304787887711724;
  3879966574647977623338;
  969991643565182261843;
  242497910885244806460;
  60624477720933029175;
  15156119430209621514;
  3789029857550928140;
  947257464387639705;
  236814366096904153;
  59203591524225675;
  14800897881056394;
  3700224470264094]%Z.
Lemma checked : regT 45 43 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fifty_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 45 43 false (lin3v05_end.Wk 46 43) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 46 44 false (lin3v05_end.Wk 47 44) dst.
Proof. intros Start Nx. exact (reg_level 45 43 table src Start Nx checked). Qed.
