From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith.
Import ListNotations.
From L3 Require Import lin3y02_level.
Local Open Scope nat_scope.
Definition r9 : LineLevel := Build_LineLevel Ordinary CrossTwo 13578 2%nat 55835 13488
  [3364]%Z.
Lemma table9 : lineT 5 r9=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem nine_entry (src dst0:Q*tape) :
 c0 -[tm]->+ src -> src -[tm]->+ dst0 -> lin3x32_frame.lineEntry 4 1 dst0 -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt 5 3 false (lin3v05_end.Wk 6 3) dst.
Proof. intros Start Run En. exact (line_level 5 r9 src dst0 Start Run En table9). Qed.
