From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e9_inv lin3e267_law lin3e269_low lin3e269_middle lin3e269_high.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition companion (a d:Z) :=
 (a=5 /\ d=24) \/ (a= -10 /\ d= -40) \/ (a= -10 /\ d= -44).
Lemma target_tail k i : (6<=k)%nat -> (2<=i)%nat ->
 exists q r, target k i=4096*q+r /\
   (r=3512 \/ r=2392 \/ r=3480 \/ r=2072 \/ r=280 \/ r=2840 \/ r=3864 \/ r=1816).
Proof.
 intros K I0. induction I0 as [|i I0 [q [r [E R]]]].
 - destruct (powZ_div 4 k 6 K) as [b B].
   change (powZ 4 6) with 4096 in B.
   pose proof (target_value k 2 ltac:(lia)) as D.
   change (powZ 10 2) with 100 in D.
   exists ((target k 2-3512)/4096),3512. split;[lia|auto].
 - cbn [target]. rewrite E. destruct R as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].
   + exists (10*q+8),2392. split;[ring|auto 10].
   + exists (10*q+5),3480. split;[ring|auto 10].
   + exists (10*q+8),2072. split;[ring|auto 10].
   + exists (10*q+5),280. split;[ring|auto 10].
   + exists (10*q+0),2840. split;[ring|auto 10].
   + exists (10*q+6),3864. split;[ring|auto 10].
   + exists (10*q+9),1816. split;[ring|auto 10].
   + exists (10*q+4),1816. split;[ring|auto 10].
Qed.
Local Opaque target.
Lemma small_clear k i a d j :
 (6<=k)%nat -> (2<=i)%nat -> companion a d -> (1<=j<=56)%nat ->
 clearance (a*target k i+d) j.
Proof.
 intros K I0 W [L U] n H.
 destruct (target_tail k i K I0) as [q [r [B R]]].
 destruct (le_dec 5 j) as [J|J].
 - destruct (width_div 5 j J) as [b E]. change (mZ 5) with 4096 in E.
   rewrite E,Z.mul_assoc in H |- *.
   destruct W as [[-> ->]|[[-> ->]|[-> ->]]];destruct R as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];lia.
 - assert (j=1%nat \/ j=2%nat \/ j=3%nat \/ j=4%nat) by lia.
   destruct H0 as [-> | [-> | [-> | ->]]];
    [change (mZ 1) with 16 in *|change (mZ 2) with 64 in *|change (mZ 3) with 256 in *|change (mZ 4) with 1024 in *];
    destruct W as [[-> ->]|[[-> ->]|[-> ->]]];destruct R as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];lia.
Qed.
