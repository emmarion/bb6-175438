From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_inv lin3e35_kap.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_law.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition shape (a d:Z) :=
 (a=1 /\ d=0) \/ (a=4 /\ d=8) \/ (a=4 /\ d=20) \/ (a=16 /\ d=80).
Theorem target_low ka i : (3<=i)%nat ->
 exists q r, target ka i=1024*q+r /\
   (r=344 \/ r=408 \/ r=24 \/ r=280 \/ r=792).
Proof.
 intro H. induction H as [|i H [q [r [E R]]]].
 - exists (1250*(5*Z.of_N (lK ka)+2)+4),344. cbn [target]. split;[ring|auto].
 - cbn [target]. rewrite E.
   destruct R as [-> | [-> | [-> | [-> | ->]]]].
   + exists (10*q+3),408. split;[ring|auto].
   + exists (10*q+4),24. split;[ring|auto].
   + exists (10*q),280. split;[ring|auto].
   + exists (10*q+2),792. split;[ring|auto].
   + exists (10*q+7),792. split;[ring|auto].
Qed.
Lemma target_suffix ka i : (3<=i)%nat ->
 exists q, target ka i=64*q+24.
Proof.
 intro H. destruct (target_low ka i H) as [q [r [U E]]].
 destruct E as [-> | [-> | [-> | [-> | ->]]]];
  [exists (16*q+5)|exists (16*q+6)|exists (16*q)|exists (16*q+4)|exists (16*q+12)];lia.
Qed.
Lemma width_div j h : (j<=h)%nat -> exists k, mZ h=k*mZ j.
Proof.
 intro H. unfold mZ. exists (4^(Z.of_nat (S h)-Z.of_nat (S j))).
 rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Definition clearance (x:Z) j :=
 forall n, x<n*mZ j -> x+4*Z.of_nat j+4<=n*mZ j.
Local Opaque target.
Lemma low_clear ka i a d j :
 (3<=i)%nat -> shape a d -> (1<=j<=56)%nat ->
 clearance (a*target ka i+d) j.
Proof.
 intros I0 W [L U] n H.
 destruct (le_dec 4 j) as [J|J].
 - destruct (width_div 4 j J) as [k K]. change (mZ 4) with 1024 in K.
   rewrite K,Z.mul_assoc in H |- *.
   destruct (target_low ka i I0) as [q [r [B R]]].
   destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];
    destruct R as [-> | [-> | [-> | [-> | ->]]]];lia.
 - destruct (target_suffix ka i I0) as [q E].
   assert (j=1%nat \/ j=2%nat \/ j=3%nat) by lia.
   destruct H0 as [-> | [-> | ->]];
    [change (mZ 1) with 16 in *|change (mZ 2) with 64 in *|change (mZ 3) with 256 in *];
    destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]];lia.
Qed.
