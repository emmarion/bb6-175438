From L3 Require lin3e584_row lin3e585_marks lin3e589_count lin3e591_path lin3e591_tests lin3e592_gate lin3e592_limit lin3e592_marker.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e584_row.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT lin3e93_sweep.p4.
From L3 Require Import lin3e585_marks lin3e591_tests lin3e592_limit.
Local Open Scope N_scope.
From Coq Require Import NArith.
From L3 Require Import lin3e592_gate lin3e592_marker lin3e591_path.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition fourthTests k h :=
 forall u,u<h -> forall j,j<=u/2 -> ~readyDigits k 2 (u-j) -> markCert k 0 u j.
Theorem fourth_only k h : fourthTests k h <-> certPath k h.
Proof.
 split.
 - intros F z H. split.
   + intros u U j J G. destruct z as [|z].
     * exact (F u U j J G).
     * exact (early_marker k (S z) u j ltac:(unfold rowIndex;lia) J
          (mark_limit k _ _ _ J G)).
   + intros l _ G. exact (early_child k z _ (child_limit k z l G)).
 - intros F u U j J G.
   assert (H:0<lin3e589_count.requests h 0) by (change (0<h);lia).
   exact (proj1 (F 0 H) u U j J G).
Qed.
