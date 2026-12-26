From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e98_real.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d16_seeds lin3d18_frame lin3d24_leftend lin3d38_level0 lin3e16_child lin3e23_body lin3e25_body lin3e67_pre lin3e69_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e67_step lin3e72_run lin3e72_ind lin3e72_join lin3e72_climb lin3e84_seq lin3e196_level lin3e196_child lin3e140_dth.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem child_short n (a : N) (G : nat) X : Nat.even n = false ->
  FF (2 * lp (seqL n) + 4) <= Z.of_N a + 2 -> Fin X ->
  exists sf nf gf, (sf <= 2 * Lp (S (lp (seqL (S n)))))%nat /\
    Z.of_nat gf = UO (S (lp (seqL (S n)))) lin3t_round.t1 sf + (Z.of_N a + 2 - tAS n + eAz (S (S n))) /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS n /\
    Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK n) ++ KA)) nf (enc (phiO (S (lp (seqL (S n)))) sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros En Ha HX. pose proof (memo_seq_closed n) as HR. pose proof HR as (HS & HN & HL & HNA).
  pose proof (lev_p (S n) (seqL n) ltac:(lia) HN HL) as Ep.
  assert (EQ : pk (S (S (S n))) = S (lp (seqL (S n)))) by (rewrite lp_S; cbn [pk Lp] in *; lia).
  destruct (even_S n En) as [He H2n].
  pose proof (pre_short (S n) (seqL n) H2n He HR (Z.of_N (a + 2)) ltac:(lia)) as PI.
  pose proof (tA_lbE (S n) (seqL n) H2n He HN HL) as HtA.
  assert (HF0 : 0 <= FF (2 * lp (seqL n) + 4) * FF (2 * lp (seqL n) + 4)) by nia.
  rewrite N2Z.id in PI.
  destruct (PI G X HX) as (sf & nf & gf & HsL & Eg & EN & Rn). rewrite EQ in HsL, Eg, Rn.
  exists sf, nf, gf. split; [exact HsL|]. unfold tAS. rewrite En. split; [lia|]. split; [lia|].
  change (retS ([2%nat; N.to_nat (a + 2)] ++ ?K) ?v) with (retS (2%nat :: N.to_nat (a + 2) :: K) v) in Rn.
  rewrite retS_two in Rn. replace (N.to_nat (a + 2) - 2)%nat with (N.to_nat a) in Rn by lia.
  assert (Ho : Nat.odd n = true) by (unfold Nat.odd; now rewrite En).
  rewrite (stack_even n Ho). exact Rn.
Qed.
Definition ChildAt (m : nat) (b : N) (X : side) (s : Q * tape) :=
  let P := S (lp (seqL (S m))) in
  exists sf nf gf, (sf <= 2 * Lp P)%nat /\
    UO P lin3t_round.t1 sf - Z.of_nat gf = tAS m - eAz (S (S m)) - a2L m b - 2 /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS m /\
    s -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK m) ++ KA)) nf (enc (phiO P sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> X).
Theorem pinch_child m b X : Nat.odd m = true -> Fin X ->
  ChildAt m b X (Barr0 (retS (map N.to_nat (pinchK m))
     ([S0]^^(Z.to_nat (a2L m b)) *> mk6 *> X))).
Proof.
  intros H HX. assert (E : Nat.even m = false) by (unfold Nat.odd in H; now apply negb_true_iff).
  pose proof (head_zero_room m b H) as H0.
  pose proof (Z.pow_pos_nonneg 16 (Z.of_nat (lp (seqL m))) ltac:(lia) ltac:(lia)).
  assert (F : FF (2 * lp (seqL m) + 4) <= Z.of_N (Z.to_N (a2L m b)) + 2).
  { unfold FF. replace (2 * lp (seqL m) + 4 + 2)%nat with (2 * lp (seqL m) + 6)%nat by lia.
    rewrite (proj1 (proj2 (lin3e98_real.pw_split _))), <- p16_4. lia. }
  destruct (child_short m (Z.to_N (a2L m b)) O X E F HX) as (sf & nf & gf & B & C & D & R).
  rewrite Z_N_nat in R. exists sf,nf,gf. split; [exact B|]. split; [lia|]. split; assumption.
Qed.
