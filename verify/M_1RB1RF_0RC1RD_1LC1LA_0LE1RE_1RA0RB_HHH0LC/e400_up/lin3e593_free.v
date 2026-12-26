From Coq Require Import Arith List Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
Import ListNotations.
From L3 Require Import lin3e592_limit lin3e591_path lin3e592_path lin3e592_room lin3e593_mark lin3e593_merge.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Theorem fourth_free k h : fourthTests k h.
Proof.
 intros u _ j J G. pose proof (mark_limit k 0 u j J G) as H.
 exists (testWidth k 0 u). split;[exact (proj1 (test_room k 0 u H))|].
 split;[exact (fourth_wok k u j H J)|intro;exact (fourth_merge k u j H J)].
Qed.
Theorem independent_tests k h : certPath k h.
Proof. exact (proj1 (fourth_only k h) (fourth_free k h)). Qed.
