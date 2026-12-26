From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3t_round lin3b1_jump lin3e9_unit lin3r20_jumpc lin3e17_bval lin3e27_merge lin3e22_climb lin3e702_origin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma jump_credit p : (1<=p)%nat ->
 2048*4^Z.of_nat (2*S p-3)=32*(4^Z.of_nat p*4^Z.of_nat (S (S p))).
Proof.
 intro H. rewrite <-Z.pow_add_r by lia.
 replace (Z.of_nat p+Z.of_nat (S (S p))) with (3+Z.of_nat (2*S p-3)) by lia.
 rewrite Z.pow_add_r by lia. change (4^3) with 64. ring.
Qed.
Theorem same_PE p K : (1<=p)%nat -> PEc (S p) K false = PEc (S p) K true.
Proof.
 intro H. unfold PEc. rewrite origin_shift. replace (S p-1)%nat with p by lia.
 change (Z.of_nat (hdd false)) with 1. change (Z.of_nat (hdd true)) with 0.
 rewrite jump_credit by exact H. ring.
Qed.
Lemma off_cost p :
 3*Z.of_N (offR (FO (S p) t1) (regN true)) -
 3*Z.of_N (offR (FO (S p) t1) (regN false)) + 1 = 4^Z.of_nat (S (S p)).
Proof.
 pose proof (six_LpN (S p)) as E.
 assert (R:Z.of_N (lin3e22_climb.p4 (S (S p)))=4^Z.of_nat (S (S p))) by (rewrite N2Z.inj_pow,nat_N_Z;reflexivity).
 change (3*Z.of_N (LpN (S p)+1) - 3*1 + 1 = 4^Z.of_nat (S (S p))). lia.
Qed.
Theorem same_OG p K : (1<=p)%nat -> OGc (S p) K false = OGc (S p) K true.
Proof.
 intro H. unfold OGc, CB. rewrite origin_shift. replace (S p-1)%nat with p by lia.
 change (Z.of_nat (hdd false)) with 1. change (Z.of_nat (hdd true)) with 0.
 rewrite jump_credit by exact H. pose proof (off_cost p) as E. replace (4^Z.of_nat (S (S p))) with (3*Z.of_N (offR (FO (S p) t1) (regN true)) - 3*Z.of_N (offR (FO (S p) t1) (regN false)) + 1) by exact E. ring.
Qed.
