From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e216_room lin3e116_abs lin3e136_gap lin3e213_train lin3e214_end lin3e605_wake lin3e611_train lin3e612_contact lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Lemma high_margin q p :
 (10<=p)%nat -> (p+6<=q)%nat ->
 4096*p4 p<=p4 q /\ 1000*(Z.of_nat p+1)<=p4 p.
Proof.
 intros P L. pose proof (compare_p4 (6+p) q ltac:(lia)) as H.
 rewrite p4plus in H. change (p4 6) with 4096 in H.
 split;[lia|]. pose proof (scale_square _ P). nia.
Qed.
Lemma high_start q p I :
 (10<=p)%nat -> (p+6<=q)%nat -> 4*I<=3*p4 (S q)+608 ->
 p4 q<=3*waiting q p I /\ p4 q<=3*residueValue q p I.
Proof.
 intros P L H. destruct (high_margin _ _ P L).
 pose proof (p4_Lp p) as C. rewrite fourS in H,C.
 unfold waiting,residueValue,wakeValue. split;lia.
Qed.
Lemma wide_gain a b j t :
 1<=a -> 4096*a<=b -> b<=3*j ->
 15*t=15*a*(j+2)-8*a*a-22 ->
 16*a*b+12*a<=64*t+80.
Proof.
 intros A B J F.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) B) as L.
 pose proof (Z.mul_le_mono_nonneg_l _ _ a ltac:(lia) J) as U.
 ring_simplify in L. ring_simplify in U. ring_simplify in F. lia.
Qed.
Theorem high_gain q p j :
 (10<=p)%nat -> (p+6<=q<=3*(p+1))%nat -> p4 q<=3*j ->
 p4 (S (S (p+q)))+12*Z.of_nat (endSize q p)<=64*trv p j+80.
Proof.
 intros P (L & U) J. destruct (high_margin _ _ P L) as [H D].
 pose proof (wide_gain (p4 p) (p4 q) j (trv p j) ltac:(pose proof (four_pos p);lia) H J (trv_formula p j)) as W.
 rewrite !fourS,p4plus. unfold endSize. lia.
Qed.
