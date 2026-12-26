From L3 Require lin3e270_merge lin3e270_range lin3e28_merge lin3e39_ncfz lin3e538_merge lin3e584_row lin3e591_adjust lin3e591_merge lin3e591_tests lin3e592_base lin3e592_landing lin3e592_limit lin3e592_room lin3e592_seed lin3e592_size lin3e592_space lin3e93_sweep lin3s7_blk.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e584_row lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_size lin3e592_base lin3e591_tests lin3e592_limit lin3e592_room lin3s7_blk lin3e591_adjust lin3e592_seed lin3e270_range lin3e592_space.
Local Open Scope nat_scope.
Local Open Scope N_scope.
From Coq Require Import NArith.
From L3 Require Import lin3e538_merge lin3e270_merge lin3e591_merge lin3e39_ncfz lin3e592_landing lin3e93_sweep.
Local Open Scope Z_scope.
Lemma slide_merge P h X :
 (5<=h /\ 2*h+h+2<=P)%nat -> 8*Z.of_nat P+11<=p4 h ->
 0<=X -> 4*X+20<p4 h -> X mod 16=8 -> okW (lowW (Z.to_N X) h) ->
 lin3e28_merge.mwin false P h h (mergeCode X h)=true.
Proof.
 intros [J K] B U L R O.
 assert (V:Z.of_N (4^N.of_nat h)=p4 h) by (rewrite p4_eq;apply powN).
 assert (D:Z.of_N (Z.to_N X)=X) by (rewrite Z2N.id;lia).
 assert (T:(Z.to_N X mod 16=8)%N) by (apply N2Z.inj;rewrite N2Z.inj_mod,D;exact R).
 unfold mergeCode.
 replace (4*X+20) with (Z.of_N (4*Z.to_N X+20)) by lia.
 rewrite neg_dm by lia. exact (next_merge P h h (Z.to_N X) ltac:(lia) K ltac:(lia) ltac:(lia) T O).
Qed.
Lemma marker_bound k z u j :
 (j<=u/2)%nat -> (lock z u<=k)%nat ->
 0<=corrected k z u j /\ 4*corrected k z u j+20<p4 (testWidth k z u).
Proof.
 intros J H. destruct (width_margin k z u H) as (_ & _ & T & U).
 pose proof (marker_shape k z u j).
 pose proof (correction_size k z u _
    (factor_size z u j ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia))) as [A B]. lia.
Qed.
Theorem early_marker k z u j :
 (3<=rowIndex z)%nat -> (j<=u/2)%nat -> (lock z u<=k)%nat ->
 markCert k z u j.
Proof.
 intros I0 J H. set (i:=rowIndex z) in *.
 destruct (width_margin k z u H) as (A & B & _).
 pose proof (base_room z u).
 destruct (marker_bound k z u j J H) as [L U].
 pose proof (corrected_suffix k z u j I0 J) as R.
 pose proof (marker_ok k z u j (Z.to_N (corrected k z u j)) I0 J H
   (Z2N.id _ L)) as O.
 assert (E:rowClass z=ucb3) by (destruct z;[unfold i,rowIndex in I0;lia|reflexivity]).
 exists (testWidth k z u). split;[exact (proj1 (test_room k z u H))|].
 rewrite E. fold i in A,B.
 split.
 - exact (slide_landing k i (testWidth k z u) (corrected k z u j) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) R O).
 - intro. exact (slide_merge _ _ _ A ltac:(lia) L U R O).
Qed.
