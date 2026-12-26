From BusyCoq Require BB62 TM.
From L3 Require lin3e699_guard lin3i22_rear lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_step lin3x16_rest lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r41 : LineLevel := Build_LineLevel Ordinary CrossFour 250555470560037441970537 0%nat 1030067927196986367633535 248873507966002485103968
  [62114134953480979880310;
   15522032249766069193725;
   3880101932041197000268;
   970000103180913730514;
   242498439607769624762;
   60624510766036793284;
   15156121495527762444;
   3789029986633298755;
   947257472455287662;
   236814366601132147;
   59203591555739925;
   14800897883026034;
   3700224470387197;
   925056117573715;
   231264029391983;
   57816007347903;
   14454001836968]%Z.
Lemma table41 : lineT 37 r41=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fortyone_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 36 33 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 37 35 false (lin3v05_end.Wk 38 35) dst.
Proof. intros Start Run En. exact (line_level 37 r41 src dst0 Start Run En table41). Qed.
Theorem fortyone_from_entry (src dst0:Q*tape) :
 let k:=level 36 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v19_hstep.childOutH 36 33 (21+4*q) (3*P+7) (4*PK k+9) (lin3v19_floor.resOf 36) dst0 /\
 lin3v22_step.handOK 36 33 (21+4*q) (3*P+7) (4*PK k+9) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 37 35 false (lin3v05_end.Wk 38 35) dst.
Proof. intros k q P Start Run H. apply (fortyone_entry src dst0 Start Run). destruct H as (Out & Hand). do 5 eexists. exact (conj (lin3x16_rest.out_std _ _ _ _ _ _ _ Out) (lin3x16_rest.hand_std _ _ _ _ _ Hand)). Qed.
