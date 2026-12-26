From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e96_ind lin3e137_cnt lin3e268_sizes lin3e36_res lin3e91_irr lin3e53_q3d lin3e72_ind lin3e17_val.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma regular_offset m : Nat.even m=true ->
 nnL m=cntA m true-i0K (S m+2).
Proof. intro E. unfold nnL,cntA,kL. rewrite E. lia. Qed.
Lemma shift_count n : Z.of_nat n=1957%Z -> n-4=1953.
Proof. lia. Qed.
Local Opaque cntA.
Lemma last_index : nnL 2=1953.
Proof. rewrite (regular_offset 2 eq_refl). exact (shift_count (cntA 2 true) chunks_five). Qed.
Definition actualFb := Z.to_N (Fb1I 3 (seqL 2) lin3e53_q3d.q3_Fb (dtsN 3924)).
Local Opaque lin3e91_irr.Fb1I.
