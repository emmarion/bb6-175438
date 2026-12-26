From L3 Require lin3e111_marg lin3e20_zone lin3e318_three lin3e35_hcr lin3e35_kap lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e41_tow lin3e42_fast lin3e714_train lin3e725_tag lin3e9_inv lin3f27_link lin3f56_lean lin3f57_clear lin3f62_scale.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e41_tow lin3e111_marg lin3e714_train.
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
Definition c3s k := 17+18*Z.of_nat (PL k 1)+10*c2z k.
Lemma second_const k : (3<=k)%nat -> c3s k=cT k 1+64*4^Z.of_nat (PL k 1).
Proof.
 intro K. rewrite <-(cTf_eq k 1 K). cbn [cTf]. rewrite conl_closed. unfold c3s. ring.
Qed.
Lemma root_residue k t : (3<=k)%nat -> (2*S t<=PbK k)%nat -> (kapT k 0+(lamT 0-1)*c2z k) mod mZ t=0.
Proof. intros K T. exact (res_tower k t 0 K T). Qed.
Theorem root_scale_ok k : (7<=k)%nat -> scaleOK (PL k 1) (c2z k) (8*k+64).
Proof.
 intros K y Y. pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
 assert (Y3:(y<=lin3e714_train.limit (PL k 3))%nat).
 { refine (Nat.le_trans _ _ _ Y (lin3f27_link.limit_mono _ _ _)). cbn [PL]. unfold Pnx. lia. }
 pose proof (third_poly k y K Y3) as B.
 assert (D:4^Z.of_nat (8*k+64)=2^128*(4^Z.of_nat k)^8).
 { rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 rewrite D. set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (E:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 set (X8:=X^8) in *. set (q:=BQ y) in *.
 unfold c2z. fold X. cbn [PL]. unfold Pnx. clearbody X8 q. lia.
Qed.
Theorem root_lean d r k (u0:nat) :
 (7<=k)%nat -> dP d=PL k 1 -> dlam d=lamT 0 -> dkap d=kapT k 0 ->
 plainRow d r -> rapid d -> (2*(8*k+64)<=u0)%nat ->
 clearOK d r u0 /\ paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros K EP EL EK A Rp U0. destruct (exponent_room k K) as [Cap _].
 assert (AP:(8*k+64<=PL k 1)%nat) by (cbn [PL];unfold Pnx,PK,PbK in *;lia).
 assert (Dv:(4|dlam d)) by (exists 17079353344;rewrite EL;reflexivity).
 assert (Cl:clearOK d r u0).
 { refine (clear_general d r (c2z k) (8*k+64) (PbK k) u0 A Dv _ Cap ltac:(rewrite EP;exact AP) U0
     ltac:(rewrite EP;exact (root_scale_ok k K))).
   intros t T. rewrite EL,EK. exact (root_residue k t ltac:(lia) T). }
 exact (conj Cl (lean_triple d r u0 A Rp ltac:(lia) Cl)).
Qed.
Local Opaque lamT kapT cT.
Lemma second_residue k t : (3<=k)%nat -> (2*S t<=PbK k)%nat ->
 (kapT k 1+(lamT 1-1)*c3s k) mod mZ t=0.
Proof.
 intros K T. pose proof (res_tower k t 1 K T) as R.
 assert (N0:mZ t<>0) by (unfold mZ;apply Z.pow_nonzero;lia).
 rewrite (second_const k K).
 assert (L1:(S t<=PL k 1)%nat) by (cbn [PL];unfold Pnx,PK,PbK in *;lia).
 apply (residue_shift _ _ _ _ _ N0 R). apply Z.divide_mul_r.
 exists (4^Z.of_nat (PL k 1-S t)). unfold mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Theorem second_scale_ok k : (7<=k)%nat -> scaleOK (PL k 2) (c3s k) (8*k+64).
Proof.
 intros K y Y. pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
 assert (Y3:(y<=lin3e714_train.limit (PL k 3))%nat).
 { refine (Nat.le_trans _ _ _ Y (lin3f27_link.limit_mono _ _ _)). cbn [PL]. unfold Pnx. lia. }
 pose proof (third_poly k y K Y3) as B.
 assert (D:4^Z.of_nat (8*k+64)=2^128*(4^Z.of_nat k)^8).
 { rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 rewrite D. set (X:=4^Z.of_nat k) in *.
 assert (A:0<X) by (unfold X;apply Z.pow_pos_nonneg;lia).
 assert (E:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 set (X8:=X^8) in *. set (q:=BQ y) in *.
 unfold c3s,c2z. fold X. cbn [PL]. unfold Pnx. clearbody X8 q. lia.
Qed.
Lemma second_room k : (7<=k)%nat -> (2*(8*k+64)<=PbK k /\ 8*k+64<=PL k 2)%nat.
Proof.
 intro K. destruct (exponent_room k K) as [Cap _]. split;[exact Cap|].
 cbn [PL]. unfold Pnx,PK,PbK in *. lia.
Qed.
Theorem second_lean d r k (u0:nat) :
 (7<=k)%nat -> dP d=PL k 2 -> dlam d=lamT 1 -> dkap d=kapT k 1 ->
 plainRow d r -> rapid d -> (2*(8*k+64)<=u0)%nat ->
 clearOK d r u0 /\ paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros K EP EL EK A Rp U0. destruct (second_room k K) as [Cap AP].
 assert (Dv:(4|dlam d)).
 { rewrite EL. exists (lamT 1/4). Local Transparent lamT. vm_compute. reflexivity. }
 assert (Cl:clearOK d r u0).
 { refine (clear_general d r (c3s k) (8*k+64) (PbK k) u0 A Dv _ Cap ltac:(rewrite EP;exact AP) U0
     ltac:(rewrite EP;exact (second_scale_ok k K))).
   intros t T. rewrite EL,EK. exact (second_residue k t ltac:(lia) T). }
 exact (conj Cl (lean_triple d r u0 A Rp ltac:(lia) Cl)).
Qed.
