From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e92_inv lin3e308_gate lin3e449_law lin3e450_amount.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma margin825 : 28*amount 6 6974 1742<2^pK 6.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.
Lemma valid825 : valOKh 6 6974 1744.
Proof. unfold valOKh. vm_compute. discriminate. Qed.
Theorem inside6974 : wide_band 6 6974 1744.
Proof.
 exact (wide_Y 6 6974 1744 ltac:(lia) ltac:(lia)
   (valOKh_exp 6 ltac:(lia) _ _ valid825) margin825).
Qed.
