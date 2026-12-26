From L3 Require lin3e111_marg lin3e123_tg lin3e20_zone lin3e35_hcr lin3e35_kap lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e41_fin lin3e42_fast lin3e566_law lin3e714_train lin3e735_plain lin3e9_inv lin3f56_lean lin3f57_clear lin3f57_third.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e111_marg lin3e123_tg lin3e714_train.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e93_sweep.p4 kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker.
From L3 Require Import lin3e41_fin.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope Z_scope.
Local Opaque lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e93_sweep.p4.
From L3 Require Import lin3f56_lean lin3f57_clear lin3e735_plain lin3e39_inst lin3e41_fin lin3e42_fast lin3e566_law lin3f57_third.
Local Open Scope Z_scope.
Lemma conl_closed n : CONLf n=18*Z.of_nat n+13-64*4^Z.of_nat n.
Proof.
 unfold CONLf.
 replace (Z.of_nat (S (2*n+4))) with (Z.succ (Z.of_nat (S (2*n+3)))) by lia.
 rewrite Z.pow_succ_r by lia. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 set (a:=4^Z.of_nat n). set (b:=4^Z.of_nat (S (2*n+3))).
 replace (54*Z.of_nat n+39-48*(4*a)-8*b+2*(4*b)) with ((18*Z.of_nat n+13-64*a)*3) by ring.
 apply Z.div_mul. lia.
Qed.
Definition c4z k := 187+18*Z.of_nat (PL k 2)+180*Z.of_nat (PL k 1)+100*c2z k.
Lemma tower_const k : (3<=k)%nat ->
 c4z k=cT k 2+(64*4^Z.of_nat (PL k 2)+640*4^Z.of_nat (PL k 1)).
Proof.
 intro K. rewrite <-(cTf_eq k 2 K). cbn [cTf]. rewrite !conl_closed. unfold c4z.
 set (W:=4^Z.of_nat (PL k (S 1))). set (U:=4^Z.of_nat (PL k (S 0))). set (c:=c2z k).
 set (n2:=Z.of_nat (PL k (S 1))). set (n1:=Z.of_nat (PL k (S 0))).
 change (PL k 2) with (PL k (S 1)). change (PL k 1) with (PL k (S 0)). fold n2 n1.
 clearbody W U c n2 n1. ring.
Qed.
Lemma residue_shift m kp l c e : m<>0 -> (kp+(l-1)*c) mod m=0 -> (m|e) -> (kp+(l-1)*(c+e)) mod m=0.
Proof.
 intros N R D. apply (Z.mod_divide _ _ N). apply (Z.mod_divide _ _ N) in R.
 replace (kp+(l-1)*(c+e)) with ((kp+(l-1)*c)+(l-1)*e) by ring.
 apply Z.divide_add_r;[exact R|apply Z.divide_mul_r;exact D].
Qed.
Local Opaque lamT kapT cT.
Lemma third_residue k t : (3<=k)%nat -> (2*S t<=PbK k)%nat ->
 (kapT k 2+(lamT 2-1)*c4z k) mod mZ t=0.
Proof.
 intros K T. pose proof (res_tower k t 2 K T) as R.
 assert (N0:mZ t<>0) by (unfold mZ;apply Z.pow_nonzero;lia).
 rewrite (tower_const k K).
 assert (D:forall n:nat,(S t<=n)%nat -> (mZ t|4^Z.of_nat n)).
 { intros n L. exists (4^Z.of_nat (n-S t)). unfold mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (L1:(S t<=PL k 1)%nat) by (cbn [PL];unfold Pnx,PK,PbK in *;lia).
 assert (L2:(S t<=PL k 2)%nat) by (cbn [PL] in *;unfold Pnx in *;lia).
 apply (residue_shift _ _ _ _ _ N0 R).
 apply Z.divide_add_r;apply Z.divide_mul_r;[exact (D _ L2)|exact (D _ L1)].
Qed.
Lemma third_poly k y :
 (7<=k)%nat -> (y<=lin3e714_train.limit (PL k 3))%nat ->
 BQ y<=2^107*(4^Z.of_nat k)^8.
Proof.
 intros K Y. pose proof (P_u k ltac:(lia)) as F.
 set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (V:Z.of_nat (4*PL k 3+16)+1<=4096*X) by (cbn [PL];unfold Pnx;lia).
 assert (M:Z.of_nat y+2<=(4096*X)^2).
 { unfold lin3e714_train.limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*PL k 3+16)) in *.
   assert (H:1<=z) by (unfold z;lia).
   transitivity ((z+1)^2);[nia|apply Z.pow_le_mono_l;lia]. }
 refine (Z.le_trans _ _ _ (BQ_poly y) _).
 transitivity (2048*((4096*X)^2)^4).
 - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
 - apply Z.eq_le_incl. ring.
Qed.
Theorem third_scale_ok k : (7<=k)%nat -> scaleOK (PL k 3) (c4z k) (8*k+64).
Proof.
 intros K y Y. pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
 pose proof (third_poly k y K Y) as B.
 assert (D:4^Z.of_nat (8*k+64)=2^128*(4^Z.of_nat k)^8).
 { rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 rewrite D. set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (E:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 set (X8:=X^8) in *. set (q:=BQ y) in *.
 unfold c4z,c2z. fold X. cbn [PL]. unfold Pnx. clearbody X8 q. lia.
Qed.
Lemma exponent_room k : (7<=k)%nat ->
 (2*(8*k+64)<=PbK k /\ 8*k+64<=PL k 3)%nat.
Proof.
 intro K. pose proof (lK_Z k ltac:(lia)) as G.
 assert (E:4^Z.of_nat k=2^Z.of_nat k*2^Z.of_nat k) by (rewrite <-Z.pow_mul_l;reflexivity).
 pose proof (Z.pow_gt_lin_r 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) as L.
 assert (S7:2^7<=2^Z.of_nat k) by (apply Z.pow_le_mono_r;lia).
 set (Y:=2^Z.of_nat k) in *. assert (H:128*Z.of_nat k<4^Z.of_nat k) by (rewrite E;change (2^7) with 128 in S7;nia).
 cbn [PL]. unfold Pnx,PK,PbK,P0K. lia.
Qed.
Theorem third_clear k (u0:nat) :
 let d:=d4K k 0 0 0 in let r:=thirdValue k 0 in
 (7<=k)%nat -> (2*(8*k+64)<=u0)%nat -> clearOK d r u0.
Proof.
 intros d r K U0. pose proof (plain_third k K) as A. fold d r in A.
 destruct (exponent_room k K) as [Cap AP].
 refine (clear_general d r (c4z k) (8*k+64) (PbK k) u0 A third_divides _ Cap AP U0 (third_scale_ok k K)).
 intros t T. exact (third_residue k t ltac:(lia) T).
Qed.
