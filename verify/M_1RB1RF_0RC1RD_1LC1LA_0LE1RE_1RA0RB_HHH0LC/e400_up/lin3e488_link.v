From Coq Require Import Arith List NArith ZArith Bool Lia.
From L3 Require Import lin3e35_kap lin3e35_hcr lin3e83_law lin3e92_crossz lin3e482_checkwin lin3e485_clock lin3e222_guard lin3e481_width lin3e28_cert lin3e488_res lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fits_digits ka : 6<=ka -> 2*S (ka+5)<=P0K ka.
Proof.
 intro H. pose proof (pK_big ka ltac:(lia)). unfold pK in *. lia.
Qed.
Lemma compact_size ka : 6<=ka ->
 N.of_nat (child_size ka)=Z.to_N (92*((p4 ka-1)/3)+24).
Proof.
 intro K. pose proof (size_eq ka ltac:(lia)).
 pose proof (lK_Z ka ltac:(lia)). rewrite p4_eq in *. lia.
Qed.
Theorem compact_window ka j : 6<=ka -> 2*S j<=P0K ka -> 4100<=reserve10 ka ->
 (0<childTest ka 10 3 (reserve10 ka))%Z ->
 winC (child_size ka) (ka+4) j 0
  (Z.to_N (childTest ka 10 3 (reserve10 ka)) mod 4^N.of_nat (S j))=arith_test ka j.
Proof.
 intros K J W A. pose proof (child_residue ka (S j) K J W) as T.
 unfold arith_test. rewrite numeric_width,compact_size by exact K.
 rewrite <-T,Z2N.inj_mod by (rewrite ?p4_eq;try lia;apply Z.pow_nonneg;lia).
 rewrite <-(radix_Z (S j)). rewrite N2Z.id. reflexivity.
Qed.
Lemma early_tests ka : 6<=ka<20 -> arith_test ka (ka+5)=true.
Proof.
 intros L.
 assert (H:forallb (fun k=>arith_test k (k+5)) (seq 6 14)=true) by (vm_compute;reflexivity).
 rewrite forallb_forall in H. apply H. apply in_seq. lia.
Qed.
