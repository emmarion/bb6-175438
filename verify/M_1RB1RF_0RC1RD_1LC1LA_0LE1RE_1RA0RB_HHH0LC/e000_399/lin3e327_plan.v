From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e36_res lin3e36_resK lin3e92_inv lin3e108_l1s.
Import ListNotations.
From L3 Require Import lin3e37_lean lin3e259_block lin3e221_start lin3e268_sizes lin3e134_fast lin3e134_inst.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition five_plan := map fst (endW 5 23 108).
Lemma plan_size : length five_plan=108 /\ trlN 433 five_plan=3.
Proof. vm_compute. split;reflexivity. Qed.
Lemma fit_last : fitsK 5 1953.
Proof.
 unfold fitsK. assert (P:Z.of_nat (PbK 5)=7848%Z) by (vm_compute;reflexivity).
 change (i0K 5) with 4. lia.
Qed.
Lemma tail_count : count5=2*S (S (pairsAt 8 201))+2*108+1.
Proof. pose proof chunks_five as C. change (count5=1957). lia. Qed.
Lemma tail_price : expOK 1739 (433+1).
Proof. unfold expOK. lia. Qed.
Lemma plan_ok Gx : (L6K 5<=Gx)%N -> trlOK 5 1739 433 Gx five_plan.
Proof. exact (l5_trl 433 Gx (le_n _) tail_price). Qed.
