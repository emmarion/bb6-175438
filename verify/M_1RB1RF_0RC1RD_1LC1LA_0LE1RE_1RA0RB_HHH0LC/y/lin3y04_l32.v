From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_step.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_level lin3y03_kid.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Four First Paid
 3929397305286355460
 3823173073731040063
 [949377090324411332;
  236946620763706127;
  59211853980125688;
  14801414230503830;
  3700256741260196;
  925058134490084;
  231264155449050;
  57816015226467;
  14454002329378;
  3613500490015;
  903375116731;
  225843778819;
  56460944680;
  14115236166]%Z.
Lemma checked : kidT 27 25 3 table=true. Proof. apply lin3ya2_fast0.y03_kid_kidT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirtytwo_from_entry (src:Q*tape) : let k:=level 28 in let q:=lastTurn k in let P:=lin3e223_place.upperP k in
 c0 -[tm]->+ src -> lin3i22_rear.nextAt 27 25 false (lin3v05_end.Wk 28 25) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v19_hstep.childOutH 28 25 (21+4*q) (3*P+7) (4*PK k+9) (lin3v19_floor.resOf 28) dst /\
  lin3v22_step.handOK 28 25 (21+4*q) (3*P+7) (4*PK k+9).
Proof. intros k q P Start Nx. exact (kid_levelH 27 25 3 table src Start Nx checked). Qed.
