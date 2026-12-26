From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e259_block lin3e83_law lin3e35_kap lin3e223_cycle lin3e308_test lin3e446_rise lin3e374_dates lin3e27_geo lin3e36_res lin3e447_bits lin3e446_cuts lin3e368_origin lin3e445_root lin3e36_resK lin3e137_cnt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma previous_gates ka irr A Q i :
 (3<=ka)%nat -> (2<=A)%nat -> exp_at ka irr A Q ->
 160*level_meter ka irr A (Q+S i)<2^pK ka ->
 gates ka (indexB irr A Q) (waitB irr A Q).
Proof.
 intros K B E H. apply (proj2 (gates_test ka _ _ K E)).
 change (160*1021*256*1021*level_meter ka irr A Q<2^pK ka).
 pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)) as P.
 induction i as [|i IH].
 - rewrite meter_later in H by assumption. unfold lam2 in H. lia.
 - replace (Q+S (S i))%nat with (Q+S i+1)%nat in H by lia.
   rewrite meter_later in H by (try assumption;apply exp_later;assumption).
   apply IH. unfold lam2 in H. lia.
Qed.
Local Open Scope nat_scope.
Lemma gates_before825 Q :
 Q<825 -> gates 6 (indexB false 24 Q) (waitB false 24 Q).
Proof.
 intro H.
 refine (previous_gates 6 false 24 Q (824-Q) ltac:(lia) ltac:(lia) (exp_six Q) _).
 replace (Q+S (824-Q)) with 825 by lia. exact (proj1 price825).
Qed.
Lemma space6 Q : Q<=823 ->
 2*pairsB false 24 (Q+1)<=cntA 3 false /\
 fitsK 6 (pairBase 6 false (pairsB false 24 Q)+10).
Proof.
 intro H.
 assert (P:Z.of_nat (PbK 6)=31400%Z) by (vm_compute;reflexivity).
 assert (I:i0K 6=5) by reflexivity.
 destruct kL_vals as (_ & _ & _ & C & _).
 change (cntA 3 false) with (S (kL 3)).
 unfold pairsB,pairsAt,pairBase,firstIndex,origin,fitsK.
 split;[clear -C H;lia|split;clear -P I H;lia].
Qed.
Lemma budget6 Q : Q<=822 -> root_budget 2 false 24 Q.
Proof.
 intro H. destruct (space6 Q ltac:(lia)) as [C F].
 exact (conj C (conj F (gates_before825 (Q+2) ltac:(lia)))).
Qed.
