From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e65_const lin3e65_tp lin3e65_lock lin3e56_memo lin3e63_step lin3e67_step lin3e69_seq lin3e69_stop lin3e69_size lin3e29_chain lin3e72_ind lin3e72_join lin3e84_seq lin3e606_map lin3b1_jump lin3e22_chk lin3e17_abs lin3e17_val lin3e608_base.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma az_core p c K gA gB j :
 Z.of_N (cwF K) mod 4=0 ->
 Z.of_N (GsL p c gA gB j) mod 4=0 ->
 Z.of_N (absQ (6*LpN p-4) (dtsN p)) mod 4=0 ->
 Z.of_N (Fb2L p c K gA gB j) mod 4=2 ->
 (N15f p c K gA gB j / 15 + 6) mod 4=3.
Proof.
 intros A B C D. destruct (N15_div p c K gA gB j) as [w W].
 rewrite W. rewrite Z.mul_comm,Z.div_mul by lia.
 pose proof (ucr_one (2*p+4) (YgL p c K gA gB j-8*Z.of_nat p-30)) as U.
 destruct (ff_scaled (2*p+4)) as [f F]. unfold N15f in W. lia.
Qed.
Lemma cost_four a x z : a mod 4=1 ->
 15*z= -(3312+5760*a)*x-678-2310*a -> z mod 4=0.
Proof. intros H E. ring_simplify in E. lia. Qed.
Lemma az_three m : tAz (seqL m) mod 4=3.
Proof.
 destruct (memo_seq_closed m) as (_ & HN & HL & _).
 assert (M:(1<=S m)%nat) by lia.
 assert (A:aL (S m) mod 4=1) by (rewrite aL_S;lia).
 pose proof (lev_pa (S m) (seqL m) M HN HL) as P.
 assert (E:Z.of_nat (lp (seqL m)) mod 4=2) by lia.
 unfold tAz. apply az_core.
 - rewrite (proj2 (EvF_lv _ _ M HN HL)). lia.
 - rewrite (proj2 (G_val _ _ M HN HL)).
   pose proof (cost_four _ _ _ A (proj1 (z_closed _ _ M HN HL (kOf (seqL m))))). lia.
 - apply debt_four;lia.
 - rewrite (proj1 (Fb2_val _ _ M HN HL)).
   generalize (TsZ (lp (seqL m)) (KfL (lp (seqL m)))
     (GsL (lp (seqL m)) (lc (seqL m)) (lgA (seqL m)) (lgB (seqL m)) (Nat.pred (kOf (seqL m))))+2).
   intro x. pose proof (sv_four (lp (seqL m)) x). lia.
Qed.
Theorem offset_three m : tAS m mod 4=3.
Proof.
 destruct (Nat.even m) eqn:H.
 - unfold tAS. rewrite H. apply az_three.
 - apply odd_offset. unfold Nat.odd. now rewrite H.
Qed.
