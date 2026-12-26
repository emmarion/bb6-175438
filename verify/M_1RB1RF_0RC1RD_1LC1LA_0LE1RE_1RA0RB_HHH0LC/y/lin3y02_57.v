From BusyCoq Require BB62 TM.
From L3 Require lin3e699_guard lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r57 : LineLevel := Build_LineLevel Ordinary CrossFour 1076127551889251617798973305395314 2%nat 4424108059969565398743897563989394 1068903577554776153376286124767628
  [266778178244531289943981076686368;
   66666620880202570837536834895114;
   16664910903263355640860376898571;
   4166118720278650043971817303468;
   1041522867446401605870174484420;
   260380291076127934703420551271;
   65095046157494349970576978917;
   16273759876153335313419563624;
   4068439865087081347261147769;
   1017109959774817264248584526;
   254277489537644752268940502;
   63569372359032465380819353;
   15892343088171946178095406;
   3973085771943850909091878;
   993271442979766750058662;
   248317860744554438938772;
   62079465186114406698697;
   15519866296527088984922;
   3879966574131677703119;
   969991643532913516833;
   242497910883228009897;
   60624477720806979390;
   15156119430201743402;
   3789029857550435758;
   947257464387608931]%Z.
Lemma table57 : lineT 53 r57=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fiftyseven_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 52 49 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 53 51 false (lin3v05_end.Wk 54 51) dst.
Proof. intros Start Run En. exact (line_level 53 r57 src dst0 Start Run En table57). Qed.
Theorem fiftyseven_from_entry (src dst0:Q*tape) :
 let k:=level 52 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ 52 49 (21+4*q) (3*P+9) (4*PK k+9) (lin3v19_floor.resOf 52) dst0 /\
 lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ 52 49 (21+4*q) (3*P+9) (4*PK k+9) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 53 51 false (lin3v05_end.Wk 54 51) dst.
Proof. intros k q P Start Run H. apply (fiftyseven_entry src dst0 Start Run). do 5 eexists. exact H. Qed.
