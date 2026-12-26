From BusyCoq Require BB62 TM.
From L3 Require lin3e699_guard lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r61 : LineLevel := Build_LineLevel Lean MergeFull 275488653283648414156537166181201711 0%nat 1132571663352208742078437776381286990 273639315854022695264329247940513716
  [68295213630600010225659155631711243;
   17066654945331858134409429733150049;
   4266217191235419044060256486035154;
   1066526392391334411256785229688812;
   266629854066278811102764668012505;
   66657354515488751284075661126283;
   16664331816318553592467706603727;
   4166082528295253840235408288519;
   1041520605462292824898853829875;
   260380149702353219647637639445;
   65095037321637056580848769525;
   16273759323912311137489755347;
   4068439830572018221592424847;
   1017109957617625832727521559;
   254277489402820288015018319;
   63569372350605936368326471;
   15892343087645288114867371;
   3973085771910934780140950;
   993271442977709491999242;
   248317860744425860310058;
   62079465186106370534403;
   15519866296526586724654;
   3879966574131646311852;
   969991643532911554879;
   242497910883227887274;
   60624477720806971726;
   15156119430201742923]%Z.
Lemma table61 : lineT 57 r61=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem sixtyone_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 56 53 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 57 55 false (lin3v05_end.Wk 58 55) dst.
Proof. intros Start Run En. exact (line_level 57 r61 src dst0 Start Run En table61). Qed.
Theorem sixtyone_full (src dst0:Q*tape) :
 let k:=level 56 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ 56 53 (20+4*q) (3*P+9) (3*PK k+8) (lin3v19_floor.resOf 56) dst0 /\
 lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ 56 53 (20+4*q) (3*P+9) (3*PK k+8) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 57 55 false (lin3v05_end.Wk 58 55) dst.
Proof. intros k q P Start Run H. apply (sixtyone_entry src dst0 Start Run). do 5 eexists. exact H. Qed.
