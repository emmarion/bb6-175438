From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Full First Paid
 64379245449811647977089
 62638867640009360492629
 [15554594247875155318994;
  3882133434592561242516;
  970127015610379324605;
  242506370752574812513;
  60625006448807108154;
  15156152475485601544;
  3789031922877299577;
  947257593470485149;
  236814374164581169;
  59203592028455476;
  14800897912570756;
  3700224472233742;
  925056117689124;
  231264029399197;
  57816007348354;
  14454001836996;
  3613500459241;
  903375114807]%Z.
Lemma checked : regT 34 32 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirtynine_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 34 32 false (lin3v05_end.Wk 35 32) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 35 33 false (lin3v05_end.Wk 36 33) dst.
Proof. intros Start Nx. exact (reg_level 34 32 table src Start Nx checked). Qed.
