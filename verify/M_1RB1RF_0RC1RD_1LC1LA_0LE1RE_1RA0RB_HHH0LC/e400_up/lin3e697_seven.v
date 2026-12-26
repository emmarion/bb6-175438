From L3 Require lin3e547_product lin3e671_law lin3e696_law lin3e697_bridge lin3e697_pair lin3e697_power.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e547_product lin3e671_law.
Local Open Scope Z_scope.
Local Opaque increase startMass limitMass lin3e309_factors.base_power lin3e309_factors.root_power lin3e546_gate.rootLimit lin3e83_law.pK lin3e35_kap.P0K.
From L3 Require Import lin3e697_bridge lin3e697_power lin3e697_pair lin3e696_law.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow.
Theorem root_seven : rootDate 7=3391%nat /\ rootCase 7 (rootDate 7).
Proof.
 destruct (paid_pair 1695) as [A B].
 assert (P:0<=paired) by (vm_compute;discriminate).
 assert (U:increase (2*1695)<=2^125402) by (rewrite A;exact paired_upper).
 assert (L:2^125438<=increase (S (2*1695))) by (rewrite B;exact paired_lower).
 destruct (exponent_window 7 (2*1695) 125402 125438
   ltac:(rewrite scale_seven;vm_compute;discriminate) ltac:(vm_compute;discriminate) ltac:(vm_compute;discriminate)
   ltac:(rewrite scale_seven;vm_compute;discriminate) ltac:(rewrite scale_seven;vm_compute;discriminate) U L) as [X Y].
 refine (root_squeeze 7 (2*1695) (le_n _) _ _ X Y).
 - rewrite A. exact (Z.pow_nonneg _ _ P).
 - exact (Z.le_trans _ _ _ (Z.pow_nonneg 2 _ ltac:(vm_compute;discriminate)) L).
Qed.
