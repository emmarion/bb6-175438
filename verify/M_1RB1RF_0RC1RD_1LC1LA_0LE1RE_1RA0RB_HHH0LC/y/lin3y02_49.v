From BusyCoq Require BB62 TM.
From L3 Require lin3e699_guard lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r49 : LineLevel := Build_LineLevel Ordinary MergeLift 16420403318622613796981404191 2%nat 67506531676781698589231835380 16310174218059938863773897164
  [4070711948311329497436234687;
   1017251905520669110680188517;
   254286360218251886609807994;
   63569926762064362243222306;
   15892377738134790128634251;
   3973087937562987284903264;
   993271578330907439736584;
   248317869203999867453298;
   62079465714829732471633;
   15519866329571796634649;
   3879966576196971927928;
   969991643661994405832;
   242497910891295565458;
   60624477721311201612;
   15156119430233257291;
   3789029857552405376;
   947257464387732032;
   236814366096909924;
   59203591524226036;
   14800897881056416;
   3700224470264096]%Z.
Lemma table49 : lineT 45 r49=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fortynine_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 44 41 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 45 43 false (lin3v05_end.Wk 46 43) dst.
Proof. intros Start Run En. exact (line_level 45 r49 src dst0 Start Run En table49). Qed.
Theorem fortynine_from_entry (src dst0:Q*tape) :
 let k:=level 44 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ 44 41 (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf 44) dst0 /\
 lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ 44 41 (21+4*q) (3*P+9) (4*PK k+9) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 45 43 false (lin3v05_end.Wk 46 43) dst.
Proof. intros k q P Start Run H. apply (fortynine_entry src dst0 Start Run). do 5 eexists. exact H. Qed.
