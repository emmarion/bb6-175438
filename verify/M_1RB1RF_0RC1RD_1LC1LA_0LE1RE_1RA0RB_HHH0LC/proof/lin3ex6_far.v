From Coq Require Import Arith Lia ZArith NArith Nnat.
Lemma pow_far k : (3<=k)%nat -> (k+61<=4^k)%nat.
Proof. intro H. induction H as [|k H IH];[cbn;lia|]. rewrite Nat.pow_succ_r'. lia. Qed.
Lemma far_six ka : (9<=ka)%nat -> (64<=Z.of_nat (4^(ka-6)) /\ Z.of_nat ka+55<=Z.of_nat (4^(ka-6)))%Z.
Proof. intro H. pose proof (pow_far (ka-6) ltac:(lia)). lia. Qed.
Lemma far_two n : (5<=n)%nat -> (64<=Z.of_nat (4^(n-2)) /\ Z.of_nat n+59<=Z.of_nat (4^(n-2)))%Z.
Proof. intro H. pose proof (pow_far (n-2) ltac:(lia)). lia. Qed.
Lemma far_big ka : (9<=ka)%nat -> (N.of_nat ka+262000<=4^N.of_nat ka)%N.
Proof.
 intro H. induction H as [|k H IH];[vm_compute;discriminate|]. rewrite Nat2N.inj_succ,N.pow_succ_r'. revert IH. generalize (4^N.of_nat k)%N. lia.
Qed.
