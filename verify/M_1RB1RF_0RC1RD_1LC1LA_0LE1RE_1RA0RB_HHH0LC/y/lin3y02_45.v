From BusyCoq Require BB62 TM.
From L3 Require lin3e699_guard lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r45 : LineLevel := Build_LineLevel Ordinary CrossTwo 64142200463369585144458605 2%nat 263697389362428510114186850 63711618039296636186616782
  [15901218548091130849360288;
   3973640255940113713594483;
   993306094602546432069559;
   248320026414313915012584;
   62079600539589023939974;
   15519874756105419081650;
   3879967102855107186468;
   969991676578124482236;
   242497912948553642464;
   60624477849889830601;
   15156119438269421590;
   3789029858054665644;
   947257464419123299;
   236814366098871878;
   59203591524348658;
   14800897881064080;
   3700224470264575;
   925056117566051;
   231264029391504]%Z.
Lemma table45 : lineT 41 r45=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fortyfive_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 40 37 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 41 39 false (lin3v05_end.Wk 42 39) dst.
Proof. intros Start Run En. exact (line_level 41 r45 src dst0 Start Run En table45). Qed.
Theorem fortyfive_from_entry (src dst0:Q*tape) :
 let k:=level 40 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ 40 37 (18+4*q) (3*P+9) (PK k+4) (lin3v19_floor.resOf 40) dst0 /\
 lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ 40 37 (18+4*q) (3*P+9) (PK k+4) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 41 39 false (lin3v05_end.Wk 42 39) dst.
Proof. intros k q P Start Run H. apply (fortyfive_entry src dst0 Start Run). do 5 eexists. exact H. Qed.
