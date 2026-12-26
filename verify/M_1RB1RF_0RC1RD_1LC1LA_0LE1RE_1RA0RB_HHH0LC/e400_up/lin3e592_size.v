From L3 Require lin3e508_dist lin3e584_row lin3e591_hit lin3e591_price lin3e592_gain lin3e592_square lin3e93_sweep.
From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e508_dist lin3e584_row lin3e591_price lin3e591_hit lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e39_inst.lamT p4.
From L3 Require Import lin3e592_square lin3e592_gain.
Definition widthAt z u := ((u+4)*area z)%nat.
Definition envelope z u := (widthAt z (S (S u))+2)%nat.
Theorem mark_size z u j : (j<=u)%nat ->
 1<=markFactor z u j<=p4 (widthAt z u).
Proof.
 intro J. unfold widthAt. rewrite Nat.mul_add_distr_r.
 exact (range_product _ _ _ _ (square_gain (S (rowIndex z)) u j J) (square_adjustment z)).
Qed.
Lemma width_le z u v : (u<=v)%nat -> (widthAt z u<=widthAt z v)%nat.
Proof. intro H. apply Nat.mul_le_mono_r. lia. Qed.
Theorem pair_size z u : 1<=pairFactor z u<=p4 (envelope z u).
Proof.
 assert (A:forall n,(n/2<=n)%nat) by (intro n;pose proof (Nat.Div0.mul_div_le n 2);lia).
 pose proof (mark_size z (S u) _ (A _)).
 pose proof (mark_size z (S (S u)) _ (A _)).
 pose proof (quad_le _ _ (width_le z (S u) (S (S u)) ltac:(lia))).
 unfold pairFactor,envelope. rewrite quad_plus. change (p4 2) with 16. lia.
Qed.
Theorem factor_size z u j : (j<=u)%nat ->
 1<=markFactor z u j<=p4 (envelope z u).
Proof.
 intro J. destruct (mark_size z u j J) as [A B]. split;[exact A|].
 refine (Z.le_trans _ _ _ B (quad_le _ _ _)).
 unfold envelope. pose proof (width_le z u (S (S u)) ltac:(lia)). lia.
Qed.
