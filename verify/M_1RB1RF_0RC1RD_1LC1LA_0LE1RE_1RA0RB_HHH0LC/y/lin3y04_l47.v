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
 4219158229798856161826989704
 4105100829655653449245351042
 [1019385888628746178985868569;
  254419496769458093589764665;
  63578244095041819417511779;
  15892897513640742913112996;
  3973120422629022640201391;
  993273608633424383039637;
  248317996097686705306451;
  62079473645681714983533;
  15519866825249991715828;
  3879966607176858279474;
  969991645598237289662;
  242497911012310745492;
  60624477728874650361;
  15156119430705972838;
  3789029857581950097;
  947257464389578577;
  236814366097025333;
  59203591524233249;
  14800897881056867;
  3700224470264124;
  925056117566023]%Z.
Lemma checked : regT 42 40 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fortyseven_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 42 40 false (lin3v05_end.Wk 43 40) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 43 41 false (lin3v05_end.Wk 44 41) dst.
Proof. intros Start Nx. exact (reg_level 42 40 table src Start Nx checked). Qed.
