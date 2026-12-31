From L3 Require Import e17_to_e54_endl e137_to_e293_walk.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require lin3e51_vbf lin3e93_sweep.
Import lin3e51_wakef lin3e51_vbf lin3e51_vseg lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma p4_powz q : p4 q = (2 ^ (2 * Z.of_nat q))%Z.
Proof. rewrite p4_eq. change 4%Z with (2 ^ 2)%Z. rewrite <- Z.pow_mul_r by lia. reflexivity. Qed.
Lemma LpN_6 j : (6 * Z.of_N (lin3b1_jump.LpN j) = 8 * 4 ^ Z.of_nat j - 2)%Z.
Proof. pose proof (six_LZ j). lia. Qed.
Lemma bneed_Z p : (Z.of_N (bneed p) = 8 * Z.of_N (lin3b1_jump.LpN p) + 1 - 3 * Z.of_nat p)%Z.
Proof. unfold bneed. pose proof (LpN_6 p) as E. pose proof (lin3e137_cnt.pow4_lin p) as L. lia. Qed.
Lemma bneedV_Z p : 1 <= p -> (Z.of_N (bneedV p) = 8 * Z.of_N (lin3b1_jump.LpN (p - 1)) + 1 - 3 * Z.of_nat p)%Z.
Proof. intro H. unfold bneedV. pose proof (LpN_6 (p - 1)) as E. pose proof (lin3e137_cnt.pow4_lin (p - 1)) as L. lia. Qed.
