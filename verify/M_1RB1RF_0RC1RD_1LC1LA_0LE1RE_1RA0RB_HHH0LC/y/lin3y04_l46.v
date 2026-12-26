From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel Four First Paid
 1054789557449714040456747420
 1026275207413913362311337756
 [254846472157186544746467139;
  63604874192364523397441163;
  15894561023760454854377942;
  3973224378410185728278246;
  993280105657255660050345;
  248318402158356095759907;
  62079499024421676326610;
  15519868411420428745881;
  3879966706312497928954;
  969991651794214569866;
  242497911399559322413;
  60624477753077686370;
  15156119432218662588;
  3789029857676493207;
  947257464395487522;
  236814366097394642;
  59203591524256331;
  14800897881058310;
  3700224470264214;
  925056117566028;
  231264029391503]%Z.
Lemma checked : regT 41 39 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fortysix_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 41 39 false (lin3v05_end.Wk 42 39) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 42 40 false (lin3v05_end.Wk 43 40) dst.
Proof. intros Start Nx. exact (reg_level 41 39 table src Start Nx checked). Qed.
