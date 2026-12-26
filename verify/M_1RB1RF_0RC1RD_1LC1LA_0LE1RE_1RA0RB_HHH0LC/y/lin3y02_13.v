From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require lin3ya2_fast0.
From L3 Require Import lin3w48_c_y01h_level.
Local Open Scope nat_scope.
Definition r13 : LineLevel := Build_LineLevel Ordinary CrossOne 3477151 2%nat 14295059 3453810
  [862003;
   215408;
   53844]%Z.
Lemma table13 : lineT 9 r13=true.
Proof. apply lin3ya2_fast0.w48_c_y01h_level_lineT_by. vm_cast_no_check (eq_refl true). Qed.
Theorem thirteen_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 8 5 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 9 7 false (lin3v05_end.Wk 10 7) dst.
Proof. intros Start Run En. exact (line_level 9 r13 src dst0 Start Run En table13). Qed.
