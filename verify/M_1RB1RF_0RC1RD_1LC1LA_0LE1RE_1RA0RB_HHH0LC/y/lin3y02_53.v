From BusyCoq Require BB62 TM.
From L3 Require lin3e699_guard lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r53 : LineLevel := Build_LineLevel Ordinary CrossTwo 4203623249567389132027239474195 3%nat 17281672109256114838843349859326 4175404599823344349126117674870
  [1042102258767700351343676080803;
   260416487813291292334128261306;
   65097308215872482972110847257;
   16273901251088476734264911338;
   4068448700962506272930369076;
   1017110512016124744935236525;
   254277524052712304572566320;
   63569374516223966068045167;
   15892343222996411512738855;
   3973085780370379938471030;
   993271443506424813550545;
   248317860777470567893822;
   62079465188171664758182;
   15519866296655667613637;
   3879966574139713867413;
   969991643533415777101;
   242497910883259401163;
   60624477720808941344;
   15156119430201866024;
   3789029857550443422;
   947257464387609410;
   236814366096902260;
   59203591524225557;
   14800897881056386]%Z.
Lemma table53 : lineT 49 r53=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fiftythree_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 48 45 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 49 47 false (lin3v05_end.Wk 50 47) dst.
Proof. intros Start Run En. exact (line_level 49 r53 src dst0 Start Run En table53). Qed.
Theorem fiftythree_from_entry (src dst0:Q*tape) :
 let k:=level 48 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ 48 45 (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf 48) dst0 /\
 lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ 48 45 (21+4*q) (3*P+9) (4*PK k+9) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 49 47 false (lin3v05_end.Wk 50 47) dst.
Proof. intros k q P Start Run H. apply (fiftythree_entry src dst0 Start Run). do 5 eexists. exact H. Qed.
