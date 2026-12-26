From L3 Require lin3e27_geo lin3w08_pow.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K.
Local Open Scope Z_scope.
Local Opaque lin3e35_kap.P0K Z.pow.
Lemma lam2_up : lin3w08_pow.UB lam2 (lin3w08_pow.lamU 0).
Proof. apply lin3w08_pow.UB_const. vm_compute. discriminate. Qed.
Lemma lam2_dn : lin3w08_pow.LB lam2 (lin3w08_pow.lamD 0).
Proof. apply lin3w08_pow.LB_const. vm_compute. discriminate. Qed.
