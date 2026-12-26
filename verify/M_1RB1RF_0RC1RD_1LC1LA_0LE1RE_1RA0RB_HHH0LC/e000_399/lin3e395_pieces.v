From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e105_tw lin3e107_cons lin3e107_cfold.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e136_gap lin3e105_skel lin3e111_conv lin3e123_tg lin3e51_vseg lin3e106_cons lin3e216_room lin3e38_lvk lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma linear_p4 P : (5<=P)%nat -> 100*Z.of_nat P<=p4 P.
Proof. intro H. rewrite p4_eq. exact (lin3e38_lvk.p4_lin _ H). Qed.
Lemma gap_size P g r a b : b<=2*Z.of_nat P ->
 inGZ g (r,2^a,2^b) -> Z.of_N g<=p4 P.
Proof.
 intros K [_ [_ H]]. refine (Z.le_trans _ _ _ H _).
 rewrite p4_eq. replace 4 with (2^2) by reflexivity.
 rewrite <-Z.pow_mul_r by lia. destruct (Z_lt_ge_dec b 0).
 - rewrite Z.pow_neg_r by lia. apply Z.pow_nonneg;lia.
 - apply Z.pow_le_mono_r;lia.
Qed.
Lemma train_bound q n :
 Z.of_nat (tlenN (dsegN q n))<=4*Z.of_nat n+3*p4 (q+n).
Proof.
 induction n as [|n IH].
 - cbn [tlenN dsegN]. pose proof (p4_pos (q+0)). lia.
 - cbn [dsegN tlenN]. rewrite Nat.add_succ_r,lin3e0_fastphi.LpF_eq,p4S'.
   pose proof (LpN3 (q+n)) as E. rewrite <-p4_eq,p4S' in E.
   pose proof (p4_pos (q+n)). lia.
Qed.
Lemma tlen_join a b : tlenN (a++b)=(tlenN a+tlenN b)%nat.
Proof. induction a;cbn [app tlenN];lia. Qed.
Lemma train_size P q n : (5<=P)%nat -> (q+n<=P)%nat ->
 Z.of_nat (tlenN (dsegN q n)) <= 4*p4 P.
Proof.
 intros H B. pose proof (train_bound q n). pose proof (compare_p4 _ _ B).
 pose proof (linear_p4 _ H). lia.
Qed.
Lemma frozen_size P q g : (5<=P)%nat -> (q<=P)%nat -> Z.of_N g<=p4 P ->
 Z.of_nat (length (fzBL q (N.to_nat g)))<=32*p4 P.
Proof.
 intros H B G. unfold fzBL. rewrite !length_app, !len_p1, flat_len.
 pose proof (rl_fz q). pose proof (p4_Lp q) as E. rewrite p4S' in E.
 pose proof (compare_p4 _ _ B). pose proof (linear_p4 _ H). lia.
Qed.
