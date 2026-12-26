From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e92_inv lin3e223_token lin3e223_place lin3e223_cycle lin3e224_rear lin3e497_balance lin3e224_balance lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition saved_amount ka i t :=
 let x:=remT ka i (2+t) in
 Z.to_N (6+(outputPsi ka x+5*outputMass ka x)/15).
Theorem saved_exact ka i t s m :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat -> carryData ka i t s m ->
 bigToken s m=saved_amount ka i t.
Proof.
 intros H I C. destruct (direct_data ka i t s m H I C) as (_ & E & _).
 unfold saved_amount. cbv zeta. rewrite <-E.
 replace (6+15*(Z.of_N (bigToken s m)-6)/15) with (Z.of_N (bigToken s m)) by lia.
 symmetry. apply N2Z.id.
Qed.
Local Open Scope nat_scope.
Definition saved_gap ka i t :=
 cycleRear ka (i+8) (S (S t)) (lowerGap ka (i+8) (S (S t)) (saved_amount ka i t)).
Local Open Scope Z_scope.
Definition amount_ok ka i t :=
 let X:=Z.of_N (saved_amount ka i t) in let x:=remT ka i (2+t) in
 3*p4 (upperP ka)<=X /\ 15*(X-6)=outputPsi ka x+5*outputMass ka x.
Theorem amount_from_child ka i t s m :
 (6<=ka)%nat -> (2*(2+t)+5<=i /\ i+6<=12*ka)%nat ->
 carryData ka i t s m -> amount_ok ka i t.
Proof.
 intros K I C. unfold amount_ok. rewrite <-(saved_exact ka i t s m K I C).
 destruct (direct_data _ _ _ _ _ K I C) as (L & U & _). exact (conj L U).
Qed.
