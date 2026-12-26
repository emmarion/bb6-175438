From L3 Require lin3e313_five lin3e313_index lin3e318_three lin3e319_cut lin3e319_cut_run lin3e322_guard_run lin3e322_indices lin3e40_w4.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e40_w4 lin3e318_three lin3e319_cut lin3e313_five lin3e313_index.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque first_bad lin3e316_place.place_guard lin3e318_probe.choice lin3e27_geo.vL lin3e257_gate.outR.
From L3 Require Import lin3e322_indices.
Theorem blank_indices :
 first_bad row5 middle_cash 24=12 /\ cut5=14.
Proof.
 destruct lin3e322_guard_run.middle_tests as (Low & High & G).
 split.
 - pose proof (middle_rapid 5 12 13 3 ltac:(lia)) as (_ & K & A & _).
   exact (threshold_cut row5 middle_cash 24 11 (lamT_ge 1)
     (positive_for_cut _ _ _ _ 12 (lamT_ge 1) K A ltac:(clear;lia) High)
     ltac:(clear;lia) Low High).
 - destruct (proj1 lin3e319_cut_run.blank_cutoff) as (_ & _ & _ & Only & _).
   exact (eq_sym (proj1 (proj1 (Only 14 ltac:(clear;lia)) G))).
Qed.
