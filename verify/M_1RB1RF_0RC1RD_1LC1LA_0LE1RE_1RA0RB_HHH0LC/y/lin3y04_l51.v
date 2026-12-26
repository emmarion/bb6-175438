From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
Definition table : RegLevel := Build_RegLevel FourLean First Paid
 1080104506828507177427709366200
 1050905812391847283006809868543
 [260962787488959021820382354676;
  65131391172981271958979755047;
  16276030488330705770883016328;
  4068581763492030185756927950;
  1017118828193029795891556955;
  254278043810156642058148064;
  63569407001007796558452280;
  15892345253294519035785392;
  3973085907263997879252820;
  993271451437275719546175;
  248317861273148746154436;
  62079465219151550846906;
  15519866298591910493361;
  3879966574260729047383;
  969991643540979225849;
  242497910883732116710;
  60624477720838486066;
  15156119430203712569;
  3789029857550558831;
  947257464387616623;
  236814366096902711;
  59203591524225585;
  14800897881056388]%Z.
Lemma checked : regT 46 44 table=true. Proof. apply lin3ya2_fast0.y03_level_regT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem fiftyone_from_entry (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt 46 44 false (lin3v05_end.Wk 47 44) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 47 45 false (lin3v05_end.Wk 48 45) dst.
Proof. intros Start Nx. exact (reg_level 46 44 table src Start Nx checked). Qed.
