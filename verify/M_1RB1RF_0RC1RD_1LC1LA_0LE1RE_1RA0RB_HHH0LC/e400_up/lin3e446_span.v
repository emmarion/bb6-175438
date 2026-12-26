From L3 Require lin3e27_geo lin3e324_norm lin3e324_price lin3e446_many lin3e446_rise.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e324_norm lin3e324_price lin3e446_many lin3e446_rise.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition drift d n :=
 lam2*lam2^d<=muL lam2^d /\ 4*(muL lam2^d)^n<=5*(lam2*lam2^d)^n.
Lemma drift18 : drift 18 23.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
Local Opaque lin3e434_base.input_weight.
Theorem shifted_weights ka irr A Q d n i j :
 (3<=ka)%nat -> (2<=A)%nat -> exp_at ka irr A Q ->
 drift (Z.of_nat d) (Z.of_nat n) -> (i<=n)%nat ->
 let V:=level_weight ka irr A Q in let W:=level_weight ka irr A (Q+i) in
 let x:=sizeR ka in
 costR (j+d*i)*V<=capR (j+d*i) 6900*x ->
 capR (S j+d*i) 15000*x<=costR (S j+d*i)*V ->
 costR j*W<=capR j 6900*x /\ capR (S j) 12000*x<=costR (S j)*W.
Proof.
 intros K B E [U R] I V W x H T.
 assert (L:0<lam2) by (unfold lam2;lia).
 assert (M:0<muL lam2) by (unfold muL;lia).
 assert (X:0<=x) by (unfold x,sizeR;apply Z.pow_nonneg;lia).
 assert (F:0<=lam2^Z.of_nat i) by (apply Z.pow_nonneg;lia).
 assert (Z0:0<=Z.of_nat d*Z.of_nat i) by (apply Z.mul_nonneg_nonneg;lia).
 destruct (slide_range lam2 (muL lam2) (Z.of_nat d) (Z.of_nat n) (Z.of_nat i)
    L (Nat2Z.is_nonneg _) ltac:(lia) U R) as [C D].
 unfold costR,capR in H,T. rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul in H,T.
 unfold W. rewrite weight_later by assumption. fold V.
 split.
 - exact (move_up_many _ _ _ _ (Z.of_nat j) V x L M F Z0 (Nat2Z.is_nonneg _) X C H).
 - exact (move_down_many _ _ _ _ (Z.of_nat (S j)) V x L M F Z0 (Nat2Z.is_nonneg _) X D T).
Qed.
