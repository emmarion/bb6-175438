From L3 Require Import lin3e115_entry lin3e92_inv lin3e89_climb lin3e89_pop.
From Coq Require Import Lia NArith ZArith Bool.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem gate5 : EntryOKb 5 1 = true.
Proof.
 unfold EntryOKb, C0K, bandR, mwB, wcB, YzC, remT.
 rewrite (KR_val 5 ltac:(lia)). vm_compute. reflexivity.
Qed.
Lemma expenses ka a : EntryOKb ka a = true ->
 bA15 ka a mod 15 = 0 /\ 0 <= roomK ka a + C0K ka a.
Proof.
 unfold EntryOKb. rewrite !andb_true_iff, Z.eqb_eq, !Z.leb_le. tauto.
Qed.
