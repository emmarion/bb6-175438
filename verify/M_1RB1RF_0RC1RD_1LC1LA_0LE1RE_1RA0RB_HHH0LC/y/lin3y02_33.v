From BusyCoq Require BB62 TM.
From L3 Require lin3e699_guard lin3i22_rear lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_step lin3x16_rest lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r33 : LineLevel := Build_LineLevel Ordinary CrossTwo 3823173073731040064 3%nat 15717589221145421863 3797508361297645338
  [947786483054824519;
   236847415920502761;
   59205656922015332;
   14801026965040794;
   3700232537960348;
   925056621796212;
   231264060905877;
   57816009317521;
   14454001960069;
   3613500466933;
   903375115288;
   225843778729;
   56460944674]%Z.
Lemma table33 : lineT 29 r33=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirtythree_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 28 25 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 29 27 false (lin3v05_end.Wk 30 27) dst.
Proof. intros Start Run En. exact (line_level 29 r33 src dst0 Start Run En table33). Qed.
Theorem thirtythree_from_entry (src dst0:Q*tape) :
 let k:=level 28 in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in
 c0 -[tm]->+ src -> src -[tm]->+ dst0 ->
 lin3v19_hstep.childOutH 28 25 (21+4*q) (3*P+7) (4*PK k+9) (lin3v19_floor.resOf 28) dst0 /\
 lin3v22_step.handOK 28 25 (21+4*q) (3*P+7) (4*PK k+9) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 29 27 false (lin3v05_end.Wk 30 27) dst.
Proof. intros k q P Start Run H. apply (thirtythree_entry src dst0 Start Run). destruct H as (Out & Hand). do 5 eexists. exact (conj (lin3x16_rest.out_std _ _ _ _ _ _ _ Out) (lin3x16_rest.hand_std _ _ _ _ _ Hand)). Qed.
