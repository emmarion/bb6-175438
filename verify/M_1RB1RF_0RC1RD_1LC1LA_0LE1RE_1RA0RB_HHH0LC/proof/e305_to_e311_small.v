(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e237_to_xx0_contact e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e305_transfer.
Import lin3e39_inst lin3e40_w4 lin3e20_zone lin3e305_room.
Lemma quartic_size P :
 4^Z.of_nat (Pnx P)=2^16*(4^Z.of_nat P)^4.
Proof.
 change (2^16) with (4^8). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia.
 f_equal. unfold Pnx. lia.
Qed.
Lemma scale_pos ka i : 0<row_scale ka i.
Proof. unfold row_scale. apply Z.mul_pos_pos;[pose proof (lamT_ge i);lia|apply Z.pow_pos_nonneg;lia]. Qed.
End lin3e305_transfer.

Module lin3e311_kappa.
Import lin3e27_geo lin3e302_slope lin3e38_lvl lin3e39_inst lin3e39_sz lin3e42_fast lin3e40_w4 lin3e20_zone lin3e304_many lin3e305_room lin3e302_positive
 lin3e305_transfer.
Import lin3e41_fin.
(* In parent units the child's offset and its minimum input have
   the same bound. The factor spread converts l-1 to the new l-1. *)
Lemma small_input k i r : (3<=k)%nat -> kapT k i<=row_scale k i ->
 let P:=PL k (S i) in r<=9*Z.of_nat (Pnx P)+111 ->
 vL (lamT (S i)) (kapT k (S i)) r<=lamT (S i)*(90*4^Z.of_nat P).
Proof.
 intros K H P R. pose proof (regA_PL k (S i) K) as Reg.
 pose proof (wide_size _ (proj1 Reg)) as X.
 pose proof (lin3e237_budget.row_const _ Reg) as C.
 unfold row_scale in H. fold P in H,X,C. unfold vL. rewrite Z.add_comm,kapT_S,lamT_S,kapLv_form.
 fold P (spread (lamT i)). pose proof (lamT_ge i) as L.
 assert (B:r-4-CONL P<=70*4^Z.of_nat P) by (unfold Pnx in R;lia).
 eapply Z.le_trans with ((lamNext (lamT i)-1)*(90*4^Z.of_nat P));[|lia].
 rewrite spread_split,(Z.mul_comm (lamT i-1) (spread _)),<-Z.mul_assoc.
 apply Z.mul_le_mono_nonneg_l;[apply spread_size;lia|].
 clear - H L B X. set (x:=4^Z.of_nat P) in *. set (l:=lamT i) in *. nia.
Qed.
Theorem next_constant ka i : (3<=ka)%nat -> kapT ka i<=row_scale ka i ->
 16*kapT ka (S i)<=row_scale ka (S i).
Proof.
 intros K H. pose proof (small_input ka i 0 K H ltac:(lia)) as B.
 unfold vL in B. rewrite Z.mul_0_r,Z.add_0_l in B.
 unfold row_scale. rewrite (PL_S ka (S i)),quartic_size.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[lia|exact B]|].
 rewrite Z.mul_assoc,(Z.mul_comm 16),<-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[pose proof (lamT_ge (S i));lia|].
 set (x:=4^Z.of_nat (PL ka (S i))).
 assert (X:1<=x) by (unfold x;apply (Z.pow_le_mono_r 4 0);lia).
 assert (T:x^1<=x^4) by (apply Z.pow_le_mono_r;lia). rewrite Z.pow_1_r in T. lia.
Qed.
Theorem threshold_bound ka i : kapT ka i<=row_scale ka i ->
 threshold ka i<=2*row_scale ka i.
Proof.
 unfold row_scale,threshold,vL.
 set (l:=lamT i).
 pose proof (lamT_ge i) as H. fold l in H.
 intro B. nia.
Qed.
End lin3e311_kappa.
