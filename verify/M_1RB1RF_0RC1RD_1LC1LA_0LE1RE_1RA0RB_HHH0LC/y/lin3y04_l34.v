From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel One First Paid
 62870356884581687471
 61170769179696641100
 [15190033445190581362;
  3791145932219298085;
  947389663682011056;
  236822627688061337;
  59204107860163188;
  14800930151841404;
  3700226487184859;
  925056243623517;
  231264037270095;
  57816007840285;
  14454001867741;
  3613500461162;
  903375114927;
  225843778707;
  56460944673;
  14115236165]%Z.
Lemma checked : regT 29 27 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirtyfour_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 29 27 false (lin3v05_end.Wk 30 27) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 30 28 false (lin3v05_end.Wk 31 28) dst.
Proof. intros Start Nx. exact (reg_level 29 27 table src Start Nx checked). Qed.
