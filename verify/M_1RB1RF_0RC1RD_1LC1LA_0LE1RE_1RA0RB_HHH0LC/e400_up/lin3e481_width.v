From Coq Require Import List Arith ZArith NArith Lia Bool.
From L3 Require Import lin3e35_kap lin3e35_hcr lin3e36_res lin3e216_room lin3e213_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition child_size ka := 2*S (PK ka)+2.
Lemma radix_Z k : Z.of_N (4^N.of_nat k)=p4 k.
Proof.
 rewrite N2Z.inj_pow,p4_eq.
 replace (Z.of_N (N.of_nat k)) with (Z.of_nat k) by lia. reflexivity.
Qed.
Lemma size_eq ka : 3<=ka ->
 (3*(8*Z.of_nat (child_size ka)+7)=736*p4 ka-139)%Z.
Proof.
 intro K. pose proof (PZ ka K). pose proof (lK_Z ka ltac:(lia)).
 unfold child_size,PK. rewrite p4_eq. lia.
Qed.
Theorem min_width ka k : 3<=ka ->
 ((8*N.of_nat (child_size ka)+7<=4^N.of_nat k)%N <-> ka+4<=k).
Proof.
 intro K. pose proof (size_eq _ K) as S.
 pose proof (radix_Z k).
 assert (P:(64<=p4 ka)%Z).
 { rewrite p4_eq. change (4^3<=4^Z.of_nat ka)%Z. apply Z.pow_le_mono_r;lia. }
 split.
 - intros H0. destruct (le_dec (ka+4) k);[assumption|].
   pose proof (compare_p4 k (ka+3) ltac:(lia)) as U.
   replace (ka+3) with (Datatypes.S (Datatypes.S (Datatypes.S ka))) in U by lia.
   rewrite !lin3e213_train.fourS in U. lia.
 - intro L. pose proof (compare_p4 (ka+4) k L) as U.
   replace (ka+4) with (Datatypes.S (Datatypes.S (Datatypes.S (Datatypes.S ka)))) in U by lia.
   rewrite !lin3e213_train.fourS in U. lia.
Qed.
