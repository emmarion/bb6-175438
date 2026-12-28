From L3 Require Import d27_to_d36_late e112_to_e216_room e206_to_e618_low e25_to_e67_next e56_to_e84_odd e63_to_e72_lev e742_to_e742_ceiling
 e74_to_e96_ind.
From L3 Require lin3e76_gap.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require lin3e221_loop lin3e35_kap lin3e93_sweep.
Import lin3e56_memo lin3e72_ind lin3e84_seq lin3e72_join lin3e69_seq lin3e206_toll lin3e221_loop lin3e35_kap lin3e472_cost lin3e742_upper
 lin3e742_ceiling lin3e93_sweep.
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
