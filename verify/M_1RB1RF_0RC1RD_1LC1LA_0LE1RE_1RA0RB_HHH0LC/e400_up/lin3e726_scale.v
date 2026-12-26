From L3 Require lin3e111_marg lin3e123_tg lin3e20_zone lin3e223_place lin3e35_hcr lin3e38_k2 lin3e39_inst lin3e714_train lin3e717_digits.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e20_zone lin3e35_hcr lin3e38_k2 lin3e39_inst lin3e111_marg lin3e123_tg lin3e223_place lin3e714_train.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e93_sweep.p4 kap2K.
From L3 Require Import lin3e717_digits.
Local Open Scope Z_scope.
Local Opaque kap3K lam3 lin3e653_start.horizonX lin3e554_source.initialUpper.
Lemma second_poly k y :
 (7<=k)%nat -> (y<=limit (Pnx (upperP k)))%nat ->
 BQ y<=2^91*(4^Z.of_nat k)^8.
Proof.
 intros K Y. pose proof (P_u k ltac:(lia)) as F.
 set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (V:Z.of_nat (4*Pnx (upperP k)+16)+1<=1024*X) by (unfold upperP,Pnx;lia).
 assert (M:Z.of_nat y+2<=(1024*X)^2).
 { unfold limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*Pnx (upperP k)+16)) in *.
   assert (H:1<=z) by (unfold z;lia).
   transitivity ((z+1)^2);[nia|apply Z.pow_le_mono_l;lia]. }
 refine (Z.le_trans _ _ _ (BQ_poly y) _).
 transitivity (2048*((1024*X)^2)^4).
 - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
 - apply Z.eq_le_incl. ring.
Qed.
Definition adjust k := -20-9*Z.of_nat (Pnx (upperP k))-3*c3z k.
Lemma second_scale k y :
 (7<=k)%nat -> (y<=limit (Pnx (upperP k)))%nat ->
 let M:=4^Z.of_nat (clearanceExp k) in
 0<adjust k /\ adjust k+256*BQ y<=M.
Proof.
 intros K Y M.
 pose proof (P_u k ltac:(lia)). pose proof (lK_Z k ltac:(lia)).
 pose proof (second_poly k y K Y).
 assert (D:M=2^128*(4^Z.of_nat k)^8).
 { unfold M,clearanceExp. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (B:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 unfold adjust,c3z,upperP,Pnx. fold X. lia.
Qed.
