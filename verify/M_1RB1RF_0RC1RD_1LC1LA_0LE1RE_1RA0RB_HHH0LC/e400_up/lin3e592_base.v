From Coq Require Import ZArith Arith Lia List.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e302_slope lin3e508_dist lin3e555_order lin3e579_speed lin3e584_row lin3e591_transfer lin3e591_orbit lin3e591_price lin3e591_hit lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lamT p4.
From L3 Require Import lin3e592_square lin3e93_sweep.
Definition lock z u := (speed (S (rowIndex z))*(u/2+1))%nat.
Lemma quad_div a b : (a<=b)%nat -> (p4 a|p4 b).
Proof.
 intro H. replace b with (b-a+a)%nat by lia. rewrite quad_plus.
 exists (p4 (b-a)). reflexivity.
Qed.
Lemma transfer_div i : (p4 (speed (S i))|gainDown (lamT i)).
Proof.
 destruct (scale_fours i) as [q Q]. rewrite <-p4_eq in Q.
 replace (speed (S i)) with (speed i+speed i)%nat by
    (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
 rewrite quad_plus. unfold gainDown.
 exists (slope (lamT i) 0 0*muL (lamT i)*q^2*lamT i).
 rewrite Q. ring.
Qed.
Lemma start_div z : (p4 (speed (S (rowIndex z)))|adjustment z).
Proof.
 destruct z as [|z];apply Z.divide_mul_l;
 [exact (transfer_div 2)|exact (transfer_div (S (rowIndex z)))].
Qed.
Theorem mark_div z u j : (j<=u/2)%nat -> (p4 (lock z u)|markFactor z u j).
Proof.
 intro H. set (i:=S (rowIndex z)).
 assert (B:(p4 (u/2*speed i)|lamT i^Z.of_nat (u-j))).
 { pose proof (Nat.Div0.mul_div_le u 2).
   destruct (scale_fours i) as [q E]. rewrite <-p4_eq in E.
   rewrite quad_times. exists (q^Z.of_nat (u/2)*lamT i^Z.of_nat (u-j-u/2)).
   replace (Z.of_nat (u-j)) with (Z.of_nat (u/2)+Z.of_nat (u-j-u/2)) by lia.
   rewrite Z.pow_add_r,E,Z.pow_mul_l by lia. ring. }
 unfold lock,markFactor,gainAt. fold i.
 rewrite Nat.mul_add_distr_l,Nat.mul_1_r,(Nat.mul_comm (speed i)),quad_plus.
 destruct B as [b D]. destruct (start_div z) as [a A]. fold i in A.
 exists (muL (lamT i)^Z.of_nat j*b*a). rewrite A,D. ring.
Qed.
Lemma lock_le z u v : (u<=v)%nat -> (lock z u<=lock z v)%nat.
Proof.
 intro H. unfold lock. apply Nat.mul_le_mono_l. pose proof (Nat.div_le_mono u v 2 ltac:(lia) H). lia.
Qed.
Theorem pair_div z u : (p4 (lock z u)|pairFactor z u).
Proof.
 unfold pairFactor. apply Z.divide_add_r;[|apply Z.divide_mul_r].
 - exact (Z.divide_trans _ _ _ (quad_div _ _ (lock_le z u (S u) ltac:(lia))) (mark_div z _ _ (le_n _))).
 - exact (Z.divide_trans _ _ _ (quad_div _ _ (lock_le z u (S (S u)) ltac:(lia))) (mark_div z _ _ (le_n _))).
Qed.
