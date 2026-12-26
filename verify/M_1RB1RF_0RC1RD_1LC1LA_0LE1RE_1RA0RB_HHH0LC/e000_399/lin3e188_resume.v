From L3 Require lin3d31_orbit.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fresh p := enc (phiON p (2*LpN p-2)).
Lemma fresh_ok p : fresh p = enc (phiO p (2*Lp p-2)).
Proof.
 unfold fresh. rewrite <- lin3d31_orbit.phiO_N,LpN_eq.
 replace (N.to_nat (2*N.of_nat (Lp p)-2)) with (2*Lp p-2) by lia. reflexivity.
Qed.
