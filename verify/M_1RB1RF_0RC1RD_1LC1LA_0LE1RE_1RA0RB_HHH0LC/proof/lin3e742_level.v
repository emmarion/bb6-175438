From L3 Require Import d27_to_d36_late e112_to_e216_room e206_to_e618_low e25_to_e67_next e56_to_e84_odd e63_to_e72_lev
 e74_to_e96_ind.
From L3 Require lin3e76_gap.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require lin3e221_loop lin3e35_kap lin3e93_sweep.
Import lin3e56_memo lin3e72_ind lin3e84_seq lin3e72_join lin3e69_seq lin3e206_toll lin3e221_loop lin3e35_kap lin3e472_cost lin3e742_upper
 lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque P0K p4 seqL lp credit lin3e65_const.aL.

(* The level price and the sequence size are the same coordinate
   at different scales. This includes the initial sequence. *)
Lemma level_price m : P0K (level m)=(8*lp (seqL m)+23)%nat.
Proof.
 destruct (memo_seq_closed (S m)) as (_ & HN & HL & _).
 unfold level. rewrite (lin3e76_gap.P0K_real (S (S m)) (seqL (S m)) ltac:(lia) HN HL),lp_S. lia.
Qed.
Lemma next_qE n : lin3e112_cls.qE (S n)=(2*P0K (level n)+5)%nat.
Proof. rewrite level_price,lp_S. lia. Qed.

Local Lemma power_cap p q t a j :
 0<=p -> 0<=q -> 0<=t -> 0<=a<=j ->
 4*p+12<=j -> 2*q<=j -> 2*t+2<=j ->
 5*(4^(2*p+6))^2+16*4^q+178*a+53+20*4^t+7936*16^q+6*q+20+3*4^(2*t+2)<=4^(j+10).
Proof.
 intros. assert (V:forall z,z<=j -> 4^z<=4^j) by (intros;apply Z.pow_le_mono_r;lia).
 assert (B:j<4^j) by (apply Z.pow_gt_lin_r;lia).
 rewrite <-Z.pow_mul_r by lia. replace (16^q) with (4^(2*q)) by (rewrite Z.pow_mul_r by lia;reflexivity).
 rewrite (Z.pow_add_r 4 j) by lia. change (4^10) with 1048576.
 pose proof (V ((2*p+6)*2) ltac:(lia)). pose proof (V q ltac:(lia)). pose proof (V t ltac:(lia)).
 pose proof (V (2*q) ltac:(lia)). pose proof (V (2*t+2) ltac:(lia)). lia.
Qed.

Lemma credit_limit m : credit m<=p4 (2*P0K (level m)+12).
Proof.
 refine (Z.le_trans _ _ _ (all_credit m) _).
 destruct (memo_seq_closed (S m)) as (_ & HN & HL & _).
 pose proof (lev_pa (S (S m)) _ ltac:(lia) HN HL).
 pose proof (lev_am (S (S m)) _ ltac:(lia) HN HL).
 pose proof (level_price m). pose proof (lp_S m).
 unfold ceiling. fold (level m). rewrite p4_eq.
 replace (Z.of_nat (2*P0K (level m)+12)) with (2*Z.of_nat (P0K (level m))+2+10) by lia.
 apply power_cap;lia.
Qed.
