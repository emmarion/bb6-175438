From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e35_kap lin3e209_supply lin3e203_ret lin3e213_train lin3e216_room lin3e357_m2 lin3e359_end lin3e93_sweep.
Local Open Scope nat_scope.
Lemma regular_size ka n : 2*P0K ka+3=n ->
 2*next_size (P0K ka)=5*n+5.
Proof. unfold next_size,end_size,tsize. lia. Qed.
Lemma scale_six : Z.of_nat (next_size (P0K 6))=157005%Z.
Proof.
 pose proof (f_equal Z.of_nat (regular_size _ _ six_size)) as E.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul in E.
 assert (V:Z.of_nat 62801=62801%Z) by (vm_compute;reflexivity).
 rewrite V in E. lia.
Qed.
Lemma ample n a : Z.of_nat n=157005%Z -> (157008+16<=a)%N ->
 (power n<=3*p4 (N.to_nat a-16))%Z.
Proof.
 intros E A. pose proof (four_pos (N.to_nat a-16)) as P.
 unfold power. rewrite <-p4_eq. pose proof (compare_p4 (n+3) (N.to_nat a-16) ltac:(lia)). lia.
Qed.
