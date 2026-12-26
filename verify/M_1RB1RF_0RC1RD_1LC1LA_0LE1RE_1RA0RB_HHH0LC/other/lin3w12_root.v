From L3 Require lin3w08_pow.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e697_power.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Z.pow.
Local Open Scope Z_scope.
Local Opaque Z.pow.
Lemma paired_pos : 0<=paired. Proof. vm_compute. discriminate. Qed.
Lemma paired_up : lin3w08_pow.UB paired (lin3w08_pow.upN (paired,0)).
Proof. apply lin3w08_pow.UB_const. exact paired_pos. Qed.
Lemma paired_dn : lin3w08_pow.LB paired (lin3w08_pow.dnN (paired,0)).
Proof. apply lin3w08_pow.LB_const. exact paired_pos. Qed.
