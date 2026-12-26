From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e259_block lin3e323_relay lin3e323_stride lin3e36_resK lin3e36_res lin3e221_start lin3e221_loop lin3e268_sizes lin3e308_five lin3e324_cost.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition prefix5 q := Nat.min 104 (119-18*(q-196)).
Lemma schedule q : 196<=q<=201 ->
 0<prefix5 (q+1)<=prefix5 q /\ front_cost 5 3 8 q (prefix5 (q+1)).
Proof.
 intro H. split;[unfold prefix5;lia|].
 replace (prefix5 (q+1)) with (lineR (q-196)) by (unfold lineR,prefix5;lia).
 pose proof (six_prices (q-196) ltac:(lia)) as T.
 replace (196+(q-196)) with q in T by lia. exact T.
Qed.
Lemma space5 q : q<=201 ->
 2*pairsAt 8 (q+1)<=count5 /\ fitsK 5 (basePair 5 (pairsAt 8 q)+10).
Proof.
 intro H. pose proof chunks_five as C.
 assert (P:Z.of_nat (PbK 5)=7848%Z) by (vm_compute;reflexivity).
 assert (I:i0K 5=4) by reflexivity.
 unfold pairsAt,fitsK,basePair. split;[clear -C H;lia|split;clear -P I H;lia].
Qed.
Lemma range5 q : 196<=q<196+5 -> ready_at 1 count5 3 8 prefix5 q.
Proof.
 intro H. destruct (schedule q ltac:(lia)) as [P B].
 destruct (space5 q ltac:(lia)) as [U F].
 exact (conj P (conj (conj U (conj F (proj2 (five_gates (q+2)) ltac:(clear -H;lia)))) B)).
Qed.
