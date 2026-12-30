From L3 Require Import b2_to_d1_level2 b2_to_s3_walk r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3b1_jump lin3b2_sim.
Import lin3r_rules lin3r_round lin3t_round lin3t_lang lin3b1_jump lin3b2_rle lin3b2_sim lin3s3_ret
 lin3d24_leftend.
From Coq Require Import List Arith Lia NArith.
Import ListNotations.
Definition Barr0 (v : side) : Q * tape :=
  cfgR 0inf 156 lin3w_episodes.XP
    (tc t1 *> [S0]^^(N.to_nat (tB - 220)) *> [S1;S1;S1] *> returned (map N.to_nat KA_head) v).
Definition startsPO'_fw := starts_fw.
Lemma Nle_nat (a b : N) : (a <= b)%N -> N.to_nat a <= N.to_nat b.
Proof. intro H. lia. Qed.
Lemma tB_ge : 220 <= N.to_nat tB.
Proof. change 220 with (N.to_nat 220). apply Nle_nat. unfold tB. lia. Qed.
(* The ordinary return leaves t zeros, including the two beside the head.
   The left edge consumes the first 220. *)
Theorem leftend_ret_frame Atop W X : Forall (le 2) Atop -> lin3w_wipe.startsPO' W = true ->
  lin3w_wipe.CHr 0inf (Atop ++ KA) W X -[tm]->+ Barr0 (returned Atop (rs (tl0 W) X)).
Proof.
  intros HA HW.
  assert (HK : Forall (le 2) (Atop ++ KA)).
  { apply Forall_app. split; [exact HA|].
    unfold KA. apply Forall_forall. intros x H. apply in_map_iff in H as [y [<- Hy]].
    change 2 with (N.to_nat 2). apply Nle_nat.
    unfold KA_N, KA_head, tB in Hy. cbn [In app] in Hy. intuition lia. }
  unfold lin3w_wipe.CHr. rewrite (lin3w_wipe.rs_tl0r W X HW).
  eapply evstep_progress_trans; [exact (walk_return _ 0inf _ HK)|].
  unfold KA, KA_N. rewrite map_app, !returned_app. cbn [returned map].
  replace (N.to_nat tB - 2) with (218 + N.to_nat (tB - 220)) by (pose proof tB_ge; lia).
  rewrite <- app_lpow_add. unfold Barr0. apply lin3w_episodes.leftend_plain.
Qed.
