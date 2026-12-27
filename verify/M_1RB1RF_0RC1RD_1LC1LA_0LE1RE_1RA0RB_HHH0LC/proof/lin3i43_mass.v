From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma lam_pos : 0<=lam2.
Proof. vm_compute. discriminate. Qed.
Local Opaque Z.pow.
