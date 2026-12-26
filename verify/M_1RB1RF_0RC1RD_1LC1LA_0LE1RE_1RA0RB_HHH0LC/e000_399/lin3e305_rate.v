From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e40_w4.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition depth_unit i := Z.of_nat (4^i).
Lemma depth_pos i : 1<=depth_unit i.
Proof. unfold depth_unit. pose proof (Nat.pow_nonzero 4 i ltac:(lia)). lia. Qed.
Lemma depth_step i : depth_unit (S i)=4*depth_unit i.
Proof. unfold depth_unit. rewrite Nat.pow_succ_r',Nat2Z.inj_mul. reflexivity. Qed.
Lemma lam_fourth l : 2<=l -> 4*lamNext l<=(4*l)^4.
Proof.
 intro L. unfold lamNext.
 eapply Z.le_trans with (4*(l*(4*l))^2).
 - apply Z.mul_le_mono_nonneg_l;[lia|]. apply Z.pow_le_mono_l;unfold muL;nia.
 - replace (4*(l*(4*l))^2) with (64*l^4) by ring.
   replace ((4*l)^4) with (256*l^4) by ring.
   pose proof (Z.pow_nonneg l 4 ltac:(lia)). lia.
Qed.
Lemma multiplier_size i : 4*lamT i<=2^(38*depth_unit i).
Proof.
 induction i as [|i IH].
 - change (4*68317413376<=2^38). lia.
 - change (4*lamNext (lamT i)<=2^(38*depth_unit (S i))).
   rewrite depth_step. replace (38*(4*depth_unit i)) with (38*depth_unit i*4) by ring.
   rewrite Z.pow_mul_r by (pose proof (depth_pos i);lia).
   pose proof (lamT_ge i) as L.
   eapply Z.le_trans;[apply lam_fourth;exact L|apply Z.pow_le_mono_l;lia].
Qed.
Local Opaque depth_unit.
Lemma period_rate i t :
 lamNext (lamT i)^Z.of_nat t<=2^(152*depth_unit i*Z.of_nat t).
Proof.
 pose proof (multiplier_size (S i)) as H.
 rewrite depth_step in H. change (4*lamNext (lamT i)<=2^(38*(4*depth_unit i))) in H.
 replace (38*(4*depth_unit i)) with (152*depth_unit i) in H by ring.
 rewrite Z.pow_mul_r by (pose proof (depth_pos i);lia).
 pose proof (lamNext_ge _ (lamT_ge i)). apply Z.pow_le_mono_l;lia.
Qed.
Lemma transfer_rate i :
 2^14*lamT i^3<=2^(129*depth_unit i).
Proof.
 pose proof (multiplier_size i) as H. pose proof (lamT_ge i).
 pose proof (depth_pos i) as U.
 eapply Z.le_trans with (2^14*(2^(38*depth_unit i))^3).
 - apply Z.mul_le_mono_nonneg_l;[lia|apply Z.pow_le_mono_l;lia].
 - rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
