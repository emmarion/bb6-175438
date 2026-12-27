From L3 Require Import b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim e12_to_e17_bval.
From BusyCoq Require BB62 Helper.
From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_round lin3k_phi lin3b1_jump lin3e51_wake.
Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e17_val lin3e51_blife lin3e51_wake.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition fzr (p : nat) : list rt := tl (tl (enc (fst (phiFN (FO p tE) (2 * LpN p - 1))))).
Definition fzB (p : nat) (r : side) : side := [S1]^^7 *> rs (T1 :: fzr p) r.
Definition fzcl (p : nat) : nat := rl (enc (fst (lin3e1b_fastphi2.phiFNW2 (FO p tE) (2 * lin3e0_fastphi.LpF p - 1)))).
Lemma fzr_eq p : (Tp :: T1 :: fzr p) = enc (phiO p (2 * Lp p - 1)).
Proof.
  unfold fzr. pose proof (Lp_pos p) as HL.
  replace (2 * LpN p - 1) with (N.of_nat (2 * Lp p - 1)) by (rewrite LpN_eq; lia).
  rewrite phiFN_eq. cbn [phiF fst]. unfold phiO.
  destruct (2 * Lp p - 1 =? 0)%nat; [reflexivity|]. destruct (2 * Lp p - 1 <=? Lp p)%nat; reflexivity.
Qed.
Lemma fzcl_eq p : fzcl p = rl (Tp :: T1 :: fzr p).
Proof.
  unfold fzcl. rewrite lin3e1b_fastphi2.phiFNW2_eq, lin3e0_fastphi.LpF_eq, fzr_eq.
  pose proof (Lp_pos p) as HL.
  replace (2 * LpN p - 1) with (N.of_nat (2 * Lp p - 1)) by (rewrite LpN_eq; lia).
  rewrite phiFN_eq. reflexivity.
Qed.
Lemma dts_dtsN p : map N.to_nat (dtsN p) = dts p.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [dtsN dts map]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq. f_equal. lia.
Qed.
Definition bneed (p : nat) : N := 8 * lin3e0_fastphi.LpF p + 1 - 3 * N.of_nat p.
Definition bchk (p : nat) (g2 : N) : bool := (Nat.leb 1 p && Nat.eqb (fzcl p) (7 * p + 11) && (bneed p <=? g2))%bool.
Lemma bchk_ok p g2 : bchk p g2 = true ->
  (1 <= p)%nat /\ bneed p <= g2 /\ bneed p + 3 * N.of_nat p = 8 * LpN p + 1 /\
  (N.to_nat (bneed p) + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12)%nat.
Proof.
  unfold bchk. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.eqb_eq in H2. apply N.leb_le in H3.
  rewrite fzcl_eq in H2. unfold bneed in *. rewrite lin3e0_fastphi.LpF_eq in *. rewrite LpN_eq in *.
  pose proof (Lp_ge p). repeat split; lia.
Qed.
