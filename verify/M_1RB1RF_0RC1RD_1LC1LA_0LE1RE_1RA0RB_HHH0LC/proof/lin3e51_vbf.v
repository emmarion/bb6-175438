From L3 Require Import e0_to_e0_fastphi e17_to_e54_endl.
From L3 Require lin3c1_entry.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3k_phi lin3b1_jump.
Import lin3r_round lin3k_phi lin3b1_jump lin3e51_blife lin3e51_wakef.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma fzr_split p : (2 <= p)%nat -> exists Y, Tp :: T1 :: Y = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) /\ fzr p = T0 :: T1 :: Y.
Proof.
  intro Hp. pose proof (fzr_eq p) as E. pose proof (lin3c1_entry.Lp_ge5 (p - 1) ltac:(lia)) as HL.
  assert (ELp : Lp p = (4 * Lp (p - 1) + 1)%nat) by (replace p with (S (p - 1)) at 1 by lia; reflexivity).
  unfold phiO in E |- *.
  replace (2 * Lp p - 1 =? 0)%nat with false in E by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp p - 1 <=? Lp p)%nat with false in E by (symmetry; apply Nat.leb_gt; lia).
  replace (2 * Lp (p - 1) - 2 =? 0)%nat with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (2 * Lp (p - 1) - 2 <=? Lp (p - 1))%nat with false by (symmetry; apply Nat.leb_gt; lia).
  assert (EB : blk p (2 * Lp p - 1 - Lp p - 1) = lin3k_phi.pA :: blk (p - 1) (2 * Lp (p - 1) - 2 - Lp (p - 1) - 1)).
  { replace p with (S (p - 1)) at 1 by lia. rewrite (lin3k_phi.blkS_A (p - 1)) by lia. f_equal. f_equal. lia. }
  rewrite EB in E.
  set (w := blk (p - 1) (2 * Lp (p - 1) - 2 - Lp (p - 1) - 1)) in *.
  exists (T0 :: enc (dg w ++ [0%nat])). split; [reflexivity|].
  cbn [dg pdig app enc dt repeat] in E. injection E as E. exact E.
Qed.
Definition bneedV (p : nat) : N := 8 * lin3e0_fastphi.LpF (p - 1) + 1 - 3 * N.of_nat p.
Definition bchkV (p : nat) (g2 : N) : bool := (Nat.leb 3 p && Nat.eqb (fzcl p) (7 * p + 11) && (bneedV p <=? g2))%bool.
Lemma bchkV_ok p g2 : bchkV p g2 = true ->
  (3 <= p)%nat /\ bneedV p <= g2 /\ bneedV p + 3 * N.of_nat p = 8 * LpN (p - 1) + 1 /\
  exists Y, Tp :: T1 :: Y = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) /\ fzr p = T0 :: T1 :: Y /\
    (N.to_nat (bneedV p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9)%nat.
Proof.
  unfold bchkV. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.eqb_eq in H2. apply N.leb_le in H3.
  rewrite fzcl_eq in H2. destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  rewrite EF in H2. cbn [rl rtl] in H2.
  unfold bneedV in *. rewrite lin3e0_fastphi.LpF_eq in *. rewrite LpN_eq in *.
  pose proof (Lp_ge (p - 1)).
  split; [exact H1|]. split; [exact H3|]. split; [lia|].
  exists Y. split; [exact EY|]. split; [exact EF|]. cbn [rl rtl]. lia.
Qed.
