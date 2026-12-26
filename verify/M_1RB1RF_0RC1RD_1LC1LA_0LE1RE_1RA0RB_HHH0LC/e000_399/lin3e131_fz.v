From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3d14_kappa lin3e51_blife lin3e51_wakef lin3e123_tg.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma Lp_mono a b : a <= b -> Lp a <= Lp b.
Proof. induction 1; [lia|]. cbn [Lp]. lia. Qed.
Lemma blk_A p c : c < Lp p -> blk (S p) (Lp (S p) - c) = pA :: blk p (Lp p - (c + 1)).
Proof.
  intro H. cbn [blk Lp]. cbv zeta. pose proof (Lp_pos p) as HL.
  replace (4 * Lp p + 1 - c =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (4 * Lp p + 1 - c <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (4 * Lp p + 1 - c <=? 2 * Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  replace (4 * Lp p + 1 - c =? 2 * Lp p + 1) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (4 * Lp p + 1 - c <=? 3 * Lp p + 1) with false by (symmetry; apply Nat.leb_gt; lia).
  f_equal. f_equal. lia.
Qed.
Theorem blk_As j : forall k c, c + j <= Lp k -> blk (j + k) (Lp (j + k) - c) = repeat pA j ++ blk k (Lp k - (c + j)).
Proof.
  induction j as [|j IH]; intros k c H.
  - cbn [Nat.add repeat app]. rewrite Nat.add_0_r. reflexivity.
  - cbn [Nat.add repeat app]. pose proof (Lp_mono k (j + k) ltac:(lia)) as HM.
    rewrite blk_A by lia. f_equal. rewrite (IH k (c + 1)) by lia. do 3 f_equal. lia.
Qed.
Lemma dsum_dgA j : dsum (dg (repeat pA j)) = j.
Proof. induction j as [|j IH]; [reflexivity|]. cbn [repeat dg pdig app dsum]. rewrite IH. lia. Qed.
Theorem fzcl_dsum p : 1 <= p -> fzcl p = 6 * p + 11 + dsum (dg (blk p (Lp p - 2))).
Proof.
  intro Hp. rewrite fzcl_eq, fzr_eq. pose proof (Lp_pos p) as HL. pose proof (Lp_ge p) as HG. unfold phiO.
  replace (2 * Lp p - 1 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p) with false by (symmetry; apply Nat.leb_gt; lia).
  rewrite rl_enc. cbn [dsum length]. rewrite lin3d14_kappa.dsum_app, length_app, lin3d14_kappa.dg_len', blk_len. cbn [dsum length].
  replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) by lia. lia.
Qed.
Theorem fzcl_split k p : 1 <= p -> k <= p -> p - k + 2 <= Lp k ->
  fzcl p + k = 7 * p + 11 + dsum (dg (blk k (Lp k - (p - k + 2)))).
Proof.
  intros Hp Hk HL. rewrite (fzcl_dsum p Hp).
  replace p with ((p - k) + k) at 2 3 by lia. rewrite (blk_As (p - k) k 2) by lia.
  rewrite dg_app, lin3d14_kappa.dsum_app, dsum_dgA. replace (2 + (p - k)) with (p - k + 2) by lia. lia.
Qed.
Theorem fzOK_iff k p : 1 <= p -> k <= p -> p - k + 2 <= Lp k ->
  (fzOK p <-> dsum (dg (blk k (Lp k - (p - k + 2)))) = k).
Proof. intros Hp Hk HL. unfold fzOK. pose proof (fzcl_split k p Hp Hk HL). lia. Qed.
Definition fzbN (p : N) (k : nat) : bool :=
  ((1 <=? p) && (N.of_nat k <=? p) && (p - N.of_nat k + 2 <=? LpN k)
   && Nat.eqb (dsum (dg (blkN k (LpN k - (p - N.of_nat k + 2))))) k)%N%bool.
Theorem fzbN_ok p k : fzbN p k = true -> fzOK (N.to_nat p).
Proof.
  unfold fzbN. intro H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply N.leb_le in H1, H2, H3. apply Nat.eqb_eq in H4. rewrite LpN_eq in *.
  apply (fzOK_iff k (N.to_nat p)); [lia|lia|lia|].
  rewrite <- blkN_eq. replace (N.of_nat (Lp k - (N.to_nat p - k + 2))) with (N.of_nat (Lp k) - (p - N.of_nat k + 2))%N by lia. exact H4.
Qed.
Lemma fz_31395 : fzOK (N.to_nat 31395). Proof. apply (fzbN_ok _ 8). vm_compute. reflexivity. Qed.
Lemma fz_2009427 : fzOK (N.to_nat 2009427). Proof. apply (fzbN_ok _ 11). vm_compute. reflexivity. Qed.
