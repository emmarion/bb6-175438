From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Three First Paid
 3747365289001
 3646061967588
 [905396547623;
  225969906578;
  56468824364;
  14115728595;
  3528839815;
  882204181;
  220550682;
  55137645;
  13784407]%Z.
Lemma checked : regT 17 15 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem twentytwo_step (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 17 15 false (lin3v05_end.Wk 18 15) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 18 16 false (lin3v05_end.Wk 19 16) dst.
Proof. intros Start Nx. exact (reg_level 17 15 table src Start Nx checked). Qed.
