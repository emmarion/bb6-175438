(* 4 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import e0_to_e0_fastphi e126_to_e402_gate e136_to_e608_balance e138_to_e612_walk e17_to_e54_endl e51_to_e107_sweep r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e201_budget.
Import lin3e126_frz2 lin3e126_foldz.
Local Open Scope Z_scope.
Lemma cube t : 20<=t ->
 1000000*((t+1)*(t+1)*(t+1)) <= 4*(1000000*(t*t*t)).
Proof.
 intro H. assert (A:20*t<=t*t) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (B:20*(t*t)<=t*t*t) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 replace ((t+1)*(t+1)*(t+1)) with (t*t*t+3*(t*t)+3*t+1) by ring. lia.
Qed.
Lemma pow_lower t : (20<=t)%nat ->
 1000000*(Z.of_nat t*Z.of_nat t*Z.of_nat t)<=4^Z.of_nat t.
Proof.
 induction 1;[vm_compute;discriminate|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. apply Z.le_trans with
 (4*(1000000*(Z.of_nat m*Z.of_nat m*Z.of_nat m)));[apply cube|];lia.
Qed.
Definition debit q := (4*(mk2 (2*q+1) q+1)+32*q+46)%nat.
Lemma cost_upper t : (20<=t)%nat -> Z.of_nat (debit (4*t+7)) <= 4^Z.of_nat t.
Proof.
 intro H. apply Z.le_trans with (1000000*(Z.of_nat t*Z.of_nat t*Z.of_nat t));[|now apply pow_lower].
 unfold debit. repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul.
 rewrite <- mk2_Z. repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul.
 set (z:=Z.of_nat t).
 assert (A:20*z<=z*z) by (apply Z.mul_le_mono_nonneg_r;unfold z;lia).
 assert (B:20*(z*z)<=z*z*z) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;unfold z in *;lia).
 unfold mk2Z. change (Z.of_nat 4) with 4. change (Z.of_nat 1) with 1.
 change (Z.of_nat 2) with 2. change (Z.of_nat 7) with 7.
 change (Z.of_nat 32) with 32. change (Z.of_nat 46) with 46.
 ring_simplify. unfold z in *. lia.
Qed.
End lin3e201_budget.

Module lin3e201_absorb.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e90_dig lin3e107_frzv lin3e126_frz2 lin3e138_life1 lin3e612_walk.
Local Open Scope nat_scope.
Section Frz2.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO p' (2 * Lp p' - 2)).
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: Y) = 8 * Lp p' + 4 * p' + 9.
Lemma wake_touch1 D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S1] *> [S0]^^(N + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp p' - 3) *> fbehind1 p' g r).
Proof. intro HS. apply (touch_walk _ _ _ _ _ _ HS). rewrite stkL_stk. exact (child_walk p' Y Hp EY N g HN (1 :: rev K3) l (3 + n) r ltac:(discriminate)). Qed.
End Frz2.
End lin3e201_absorb.

Module lin3e201_law.
Import lin3s7_blk List lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3e51_blife lin3e51_wakef lin3e90_inv
 lin3e126_foldz lin3e201_budget.
Local Open Scope nat_scope.
Definition front t := 3*t+7.
Definition needed t := N.to_nat (bneedG (front t)).
Lemma layout t : 20<=t ->
 let p:=front t in let j:=p-1 in
 debit (4*t+7)<=6*Lp j /\
 exists Y, Tp :: T1 :: Y = enc (phiO j (2 * Lp j - 2)) /\ fzr p = T0 :: T1 :: Y /\
 needed t + rl (Tp :: T1 :: Y) = 8 * Lp j + 4 * j + 9.
Proof.
 intros H p j. pose proof (cost_upper t H) as A.
 pose proof (lin3k_phi.Lp_Z j) as L.
 assert (J: (4^Z.of_nat t <= 4^Z.of_nat (S j))%Z) by
  (apply Z.pow_le_mono_r;unfold j,p,front;lia).
 pose proof (Lp_pos j). assert (C:debit (4*t+7)<=6*Lp j) by lia.
 split; [exact C|]. destruct (bchkG_ok p (bneedG p)) as (_ & _ & _ & E);[|exact E].
 unfold bchkG. rewrite Bool.andb_true_iff, Bool.andb_true_iff, Nat.leb_le, !N.leb_le.
 rewrite fzcl_eq,fzr_eq,lin3e0_fastphi.LpF_eq,LpN_eq.
 pose proof (clO_le p (2*Lp p-1)) as U. unfold clO in U.
 fold j. unfold debit in C. unfold j,p,front in *. lia.
Qed.
End lin3e201_law.

Module lin3e203_parent.
Import lin3e201_law lin3e203_ret.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition sizeV t := 7*t+17.
Definition roomV t g := (power (sizeV t)<=Z.of_nat (g-needed t))%Z.
End lin3e203_parent.
