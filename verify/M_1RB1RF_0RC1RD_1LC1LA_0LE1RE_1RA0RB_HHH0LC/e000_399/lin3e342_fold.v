From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e123_chk lin3e123_inst lin3e123_data lin3e131_fz lin3e332_test.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition next119 :=
 A (repeat (g 3 502356 502357) 10 ++ repeat (g 3 2009428 2009429) 6 ++
  [d 1004712 1;d 1 1004711;d 0 1]) 1 4018856 4018857.
Definition aligned r :=
  firstn 118 (corrected r) ++ next119::skipn 119 (corrected r).
Lemma aligned_check : forallb (fun r => cfull4 K1 0 15700%N 1000000000 (aligned r) r5_ss
 (KV, 1%nat, 16411559%N, 900000000)) [0;1;2;3] = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aligned_fz r : Forall fzI (aligned r).
Proof.
 assert (H:Forall fzI (corrected r)).
 { constructor;[exact I|]. exact (Forall_inv_tail (r5_fz r fz_31395 fz_2009427)). }
 unfold aligned. apply Forall_app. split.
 - rewrite <- (firstn_skipn 118 (corrected r)) in H. exact (proj1 (proj1 (Forall_app _ _ _) H)).
 - constructor;[exact I|]. rewrite <- (firstn_skipn 119 (corrected r)) in H.
   exact (proj2 (proj1 (Forall_app _ _ _) H)).
Qed.
