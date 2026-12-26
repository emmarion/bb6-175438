From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e9_inv lin3e39_inst lin3e110_c0 lin3e508_dist lin3e516_order lin3e585_unit lin3e579_speed lin3e585_odd lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
Lemma pre_width x i h n :
 odd_at n (15*(lamT i*x)) ->
 (x mod mZ h=0 <-> (speed i+S h<=n)%nat).
Proof.
 intros A. pose proof (width15 (speed i+h) _ _ A) as W.
 replace (speed i+S h)%nat with (S (speed i+h)) by lia.
 rewrite <-W. destruct (scale_digit i) as [a E]. rewrite E.
 unfold mZ. replace (S (speed i+h)) with (speed i+S h)%nat by lia.
 rewrite <-!p4_eq,quad_plus.
 assert (P:=quad_pos (speed i)). assert (Q:=quad_pos (S h)).
 rewrite !Z.mod_divide by nia. split.
 - intros [b B]. rewrite B. exists ((1+2*a)*b). ring.
 - intros [b B].
   assert (H:(p4 (S h) | (1+2*a)*x)).
   { exists b. apply (Z.mul_reg_l _ _ (p4 (speed i)));[lia|].
     rewrite Z.mul_assoc,B. ring. }
   rewrite p4_eq in H |- *. apply Z.mod_divide;[apply Z.pow_nonzero;lia|].
   apply (odd_cancel (1+2*a));[|apply Z.mod_divide;[apply Z.pow_nonzero;lia|exact H]].
   apply Z.odd_spec. exists a. ring.
Qed.
