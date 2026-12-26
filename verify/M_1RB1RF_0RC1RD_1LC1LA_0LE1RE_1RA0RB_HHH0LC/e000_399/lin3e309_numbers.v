From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e308_narrow lin3e309_factors.
Local Open Scope Z_scope.
Lemma marker_ratio :
 2^207*lam2^104<=muL lam2^104 /\ muL lam2^104<=2^208*lam2^104.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma before_price : 2^300*meter 5 8 195<=base_power 5.
Proof. apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma after_price : base_power 5<=2^270*meter 5 8 196.
Proof. apply Z.leb_le;vm_compute;reflexivity. Qed.
