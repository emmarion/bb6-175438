From L3 Require lin3e111_marg lin3e123_tg lin3e20_zone lin3e318_three lin3e35_hcr lin3e35_kap lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e41_tow lin3e42_fast lin3e714_train lin3e725_tag lin3e9_inv lin3f27_link lin3f56_lean lin3f57_clear lin3f62_scale.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e41_tow lin3e111_marg lin3e123_tg lin3e714_train.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e93_sweep.p4 kap2K.
Local Open Scope Z_scope.
Local Opaque lin3e659_bound.wideMarker.
From L3 Require Import lin3e318_three lin3e725_tag.
Local Open Scope Z_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3f27_link.
Local Open Scope Z_scope.
Local Opaque lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e93_sweep.p4.
From L3 Require Import lin3f56_lean lin3f57_clear lin3e318_three lin3e39_inst lin3e42_fast lin3f62_scale.
Local Open Scope Z_scope.
Definition c5z k := 17+18*Z.of_nat (PL k 3)+10*c4z k.
Lemma fourth_const k : (3<=k)%nat ->
 c5z k=cT k 3+(64*4^Z.of_nat (PL k 3)+640*4^Z.of_nat (PL k 2)+6400*4^Z.of_nat (PL k 1)).
Proof.
 intro K. rewrite <-(cTf_eq k 3 K).
 change (cTf k 3) with (4+CONLf (PL k 3)+10*cTf k 2).
 rewrite (cTf_eq k 2 K),conl_closed. pose proof (tower_const k K) as T. unfold c5z.
 generalize dependent (c4z k). generalize (cT k 2) (4^Z.of_nat (PL k 3)) (4^Z.of_nat (PL k 2)) (4^Z.of_nat (PL k 1)).
 intros. lia.
Qed.
Lemma fourth_residue k t : (3<=k)%nat -> (2*S t<=PbK k)%nat ->
 (kapT k 3+(lamT 3-1)*c5z k) mod mZ t=0.
Proof.
 intros K T. pose proof (res_tower k t 3 K T) as R.
 assert (N0:mZ t<>0) by (unfold mZ;apply Z.pow_nonzero;lia).
 rewrite (fourth_const k K).
 assert (D:forall n:nat,(S t<=n)%nat -> (mZ t|4^Z.of_nat n)).
 { intros n L. exists (4^Z.of_nat (n-S t)). unfold mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (L1:(S t<=PL k 1)%nat) by (cbn [PL];unfold Pnx,PK,PbK in *;lia).
 assert (L2:(S t<=PL k 2)%nat) by (cbn [PL] in *;unfold Pnx in *;lia).
 assert (L3:(S t<=PL k 3)%nat) by (cbn [PL] in *;unfold Pnx in *;lia).
 apply (residue_shift _ _ _ _ _ N0 R).
 apply Z.divide_add_r;[apply Z.divide_add_r|];apply Z.divide_mul_r;[exact (D _ L3)|exact (D _ L2)|exact (D _ L1)].
Qed.
Lemma fourth_poly k y :
 (7<=k)%nat -> (y<=lin3e714_train.limit (PL k 4))%nat ->
 BQ y<=2^123*(4^Z.of_nat k)^8.
Proof.
 intros K Y. pose proof (P_u k ltac:(lia)) as F.
 set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (V:Z.of_nat (4*PL k 4+16)+1<=16384*X) by (cbn [PL];unfold Pnx;lia).
 assert (M:Z.of_nat y+2<=(16384*X)^2).
 { unfold lin3e714_train.limit in Y. rewrite Nat.pow_2_r in Y. apply Nat2Z.inj_le in Y.
   rewrite Nat2Z.inj_mul in Y. set (z:=Z.of_nat (4*PL k 4+16)) in *.
   assert (H:1<=z) by (unfold z;lia).
   transitivity ((z+1)^2);[nia|apply Z.pow_le_mono_l;lia]. }
 refine (Z.le_trans _ _ _ (BQ_poly y) _).
 transitivity (2048*((16384*X)^2)^4).
 - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
 - apply Z.eq_le_incl. ring.
Qed.
Theorem fourth_scale_ok k : (7<=k)%nat -> scaleOK (PL k 4) (c5z k) (8*k+80).
Proof.
 intros K y Y. pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
 pose proof (fourth_poly k y K Y) as B.
 assert (D:4^Z.of_nat (8*k+80)=2^160*(4^Z.of_nat k)^8).
 { rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 80) with 80. change (Z.of_nat 8) with 8. ring. }
 rewrite D. set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (E:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 set (X8:=X^8) in *. set (q:=BQ y) in *.
 unfold c5z,c4z,c2z. fold X. cbn [PL]. unfold Pnx. clearbody X8 q. lia.
Qed.
Lemma fourth_room k : (7<=k)%nat -> (2*(8*k+80)<=PbK k /\ 8*k+80<=PL k 4)%nat.
Proof.
 intro K. pose proof (lK_Z k ltac:(lia)) as G.
 assert (E:4^Z.of_nat k=2^Z.of_nat k*2^Z.of_nat k) by (rewrite <-Z.pow_mul_l;reflexivity).
 pose proof (Z.pow_gt_lin_r 2 (Z.of_nat k) ltac:(lia) ltac:(lia)) as L.
 assert (S7:2^7<=2^Z.of_nat k) by (apply Z.pow_le_mono_r;lia).
 set (Y:=2^Z.of_nat k) in *. assert (H:128*Z.of_nat k<4^Z.of_nat k) by (rewrite E;change (2^7) with 128 in S7;nia).
 assert (H2:16384<=4^Z.of_nat k) by (rewrite E;change (2^7) with 128 in S7;nia).
 cbn [PL]. unfold Pnx,PK,PbK,P0K. lia.
Qed.
Lemma fourth_divides : (4|lamT 3).
Proof. exists (lamT 3/4). vm_compute. reflexivity. Qed.
Theorem fourth_lean_any d r k (u0:nat) :
 (7<=k)%nat -> dP d=PL k 4 -> dlam d=lamT 3 -> dkap d=kapT k 3 ->
 plainRow d r -> rapid d -> (2*(8*k+80)<=u0)%nat ->
 clearOK d r u0 /\ paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros K EP EL EK A Rp U0. destruct (fourth_room k K) as [Cap AP].
 assert (Cl:clearOK d r u0).
 { refine (clear_general d r (c5z k) (8*k+80) (PbK k) u0 A ltac:(rewrite EL;exact fourth_divides) _ Cap
     ltac:(rewrite EP;exact AP) U0 ltac:(rewrite EP;exact (fourth_scale_ok k K))).
   intros t T. rewrite EL,EK. exact (fourth_residue k t ltac:(lia) T). }
 exact (conj Cl (lean_triple d r u0 A Rp ltac:(lia) Cl)).
Qed.
