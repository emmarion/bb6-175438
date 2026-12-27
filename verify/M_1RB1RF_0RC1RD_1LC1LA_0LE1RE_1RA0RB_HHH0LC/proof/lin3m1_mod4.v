From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3d14_kappa.
From Coq Require Import List Arith Lia ZArith.
Import ListNotations.
Local Open Scope Z_scope.
Lemma dsum_phiO_0 q : dsum (phiO q 0) = (4 + SW q)%nat.
Proof. unfold phiO, SW. cbn [Nat.eqb dsum]. rewrite dsum_app. cbn [dsum]. lia. Qed.
