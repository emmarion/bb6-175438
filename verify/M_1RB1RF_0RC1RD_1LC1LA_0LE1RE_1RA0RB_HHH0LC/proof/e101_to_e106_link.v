(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3d38_level0.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds e17_to_e54_endl e22_to_e57_ev e25_to_e67_next e56_to_e71_step e56_to_e84_odd
 e63_to_e72_lev e70_to_e84_gen e74_to_e96_ind r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e101_root.
Import lin3e70_step lin3e84_level lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3d18_frame lin3d24_leftend lin3d38_level0 lin3e16_child lin3e23_body
 lin3e25_body lin3e67_pre lin3e56_memo lin3e67_step lin3e72_ind lin3e72_join lin3e84_seq lin3e71_step.
Lemma Fin_fzrest q R : Fin R -> Fin ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R).
Proof. intro H. rewrite lin3b1_jump.rs_flat. apply (Fin_app [S1]). apply Fin_app. exact H. Qed.
Theorem child_short n (a : N) (G : nat) X : Nat.even n = false ->
  FF (2 * lp (seqL n) + 4) <= Z.of_N a + 2 -> Fin X -> let t := levelTime (S n) (seqL n) in
  exists sf nf gf, (sf <= 2 * Lp (S (lp (seqL (S n)))))%nat /\
    Z.of_nat gf = UO (S (lp (seqL (S n)))) lin3t_round.t1 sf + (Z.of_N a + 2 - t + eAz (S (S n))) /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = t /\
    Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK n) ++ KA)) nf (enc (phiO (S (lp (seqL (S n)))) sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros En Ha HX t. pose proof (seq_level n) as HL. destruct (even_S n En) as [E _].
  destruct (lin3e67_lock.level_lock _ _ (seq_level (S n))) as (EQ & _).
  destruct (level_stop (S n) _ ltac:(lia) HL) as (_ & _ & _ & _ & Short). specialize (Short E).
  pose proof (level_prefix (S n) _ ltac:(lia) HL (seq_runs n) (Z.of_N (a + 2)) ltac:(lia)) as PI.
  pose proof (proj1 (level_time (S n) _ ltac:(lia) HL)) as Low. fold t in PI, Low. fold (pinchK n) in PI.
  pose proof (Z.square_nonneg (FF (2 * lp (seqL n) + 4))) as Sq.
  unfold prefixAt in PI. rewrite N2Z.id, <- EQ in PI.
  destruct (PI G X HX) as (sf & nf & gf & Hs & Eg & EN & Rn).
  exists sf, nf, gf. split; [exact Hs|]. split; [lia|]. split; [lia|].
  change (retS ([2%nat; N.to_nat (a + 2)] ++ ?K) ?v) with (retS (2%nat :: N.to_nat (a + 2) :: K) v) in Rn.
  rewrite retS_two in Rn. replace (N.to_nat (a + 2) - 2)%nat with (N.to_nat a) in Rn by lia. exact Rn.
Qed.
End lin3e101_root.
