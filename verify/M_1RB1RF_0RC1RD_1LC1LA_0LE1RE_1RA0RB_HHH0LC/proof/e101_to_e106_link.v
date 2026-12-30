(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds c4_to_e30_gen d25_to_s5_absorb d27_to_d36_late e17_to_e54_endl
 e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e35_to_e702_origin e50_to_e54_e3end e50_to_e87_run e56_to_e71_step e56_to_e84_odd e61_to_e112_gap
 e63_to_e72_lev e68_to_e70_alg e70_to_e84_gen e72_climb_to_climb e72_to_e76_num e74_to_e96_ind e77_to_e98_inst e98_to_e106_ev r2_to_r6_sym
 r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e101_root.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d16_seeds lin3d18_frame lin3d24_leftend lin3d38_level0 lin3e16_child
 lin3e23_body lin3e25_body lin3e67_pre lin3e69_seq lin3e56_memo lin3e63_step lin3e67_step lin3e70_chk lin3e70_step lin3e72_ind lin3e72_join lin3e84_even
 lin3e84_seq lin3e71_step lin3e91_sweep.
Lemma fzB_mk6 q R : lin3e51_wakef.fzB q R = mk6 *> [S0]^^0 *> ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R).
Proof. reflexivity. Qed.
Lemma Fin_fzrest q R : Fin R -> Fin ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R).
Proof. intro H. rewrite lin3b1_jump.rs_flat. apply (Fin_app [S1]). apply Fin_app. exact H. Qed.
Theorem child_short n (a : N) (G : nat) X : Nat.even n = false ->
  FF (2 * lp (seqL n) + 4) <= Z.of_N a + 2 -> Fin X ->
  exists sf nf gf, (sf <= 2 * Lp (S (lp (seqL (S n)))))%nat /\
    Z.of_nat gf = UO (S (lp (seqL (S n)))) lin3t_round.t1 sf + (Z.of_N a + 2 - tAS n + eAz (S (S n))) /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS n /\
    Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK n) ++ KA)) nf (enc (phiO (S (lp (seqL (S n)))) sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> mk6 *> [S0]^^G *> X).
Proof.
  intros En Ha HX. destruct (prefixes n _ (memo_seq_closed n)) as (_ & Low & Run).
  pose proof (memo_seq_closed (S n)) as (_ & _ & (EQ & _) & _).
  unfold timeAt in Run, Low. fold (tAS n) in Run, Low. fold (pinchK n) in Run.
  rewrite En in Run. pose proof (Run (Z.of_N (a + 2)) ltac:(lia)) as PI.
  unfold prefixAt in PI. rewrite N2Z.id, <- EQ in PI.
  destruct (PI G X HX) as (sf & nf & gf & Hs & Eg & EN & Rn).
  exists sf, nf, gf. split; [exact Hs|]. split; [lia|]. split; [nia|].
  change (retS ([2%nat; N.to_nat (a + 2)] ++ ?K) ?v) with (retS (2%nat :: N.to_nat (a + 2) :: K) v) in Rn.
  rewrite retS_two in Rn. replace (N.to_nat (a + 2) - 2)%nat with (N.to_nat a) in Rn by lia. exact Rn.
Qed.
Theorem root_law n (Zc : N) R : Nat.even n = false ->
  16 * FF (2 * lp (seqL n) + 4) <= Z.of_N Zc + 1 -> Fin R ->
  exists sf nf gf, (sf <= 2 * Lp (S (lp (seqL (S n)))))%nat /\
    Z.of_nat gf = UO (S (lp (seqL (S n)))) lin3t_round.t1 sf + (Z.of_N Zc + 1 - tAS n + eAz (S (S n))) /\
    Z.of_nat nf + 3 * Z.of_nat sf + 6 = tAS n /\
    lin3w_wipe.CHr 0inf (map N.to_nat (pinchK n) ++ KA) (repeat Tp (N.to_nat Zc)) (lin3e51_wakef.fzB (S (lp (seqL (S n)))) R) -[tm]->+
    cfgR (ls 0inf (map N.to_nat (pinchK n) ++ KA)) nf (enc (phiO (S (lp (seqL (S n)))) sf))
      (lin3t_round.tc lin3t_round.t1 *> [S0]^^gf *> lin3e51_wakef.fzB (S (lp (seqL (S n)))) R).
Proof.
  intros En HZ HR. set (q := S (lp (seqL (S n)))).
  assert (HF1 : 1 <= FF (2 * lp (seqL n) + 4)) by (unfold FF; apply (Z.pow_le_mono_r 4 0); lia).
  destruct (child_short n (Zc - 1) 0 ([S1] *> rs (T1 :: lin3e51_wakef.fzr q) R) En ltac:(lia) (Fin_fzrest q R HR))
    as (sf & nf & gf & Hs & Eg & En' & Rn).
  exists sf, nf, gf. split; [exact Hs|]. split; [subst q; lia|]. split; [exact En'|].
  pose proof (pinchK_ge2 n) as HK.
  pose proof (lin3e52_even.walk_outX (map N.to_nat (pinchK n)) [] (repeat Tp (N.to_nat Zc)) (lin3e51_wakef.fzB q R)) as W.
  rewrite app_nil_r in W. cbn [app] in W.
  assert (ES : N.to_nat Zc = S (N.to_nat (Zc - 1))) by lia.
  specialize (W HK ltac:(rewrite ES; reflexivity)).
  rewrite ES in W at 2. rewrite rs_tl0_rep in W.
  unfold lin3w_wipe.CHr in *. rewrite lin3s3_vdesc.ls_app4 in Rn |- *.
  eapply progress_trans; [exact W|]. rewrite fzB_mk6. fold q in Rn. exact Rn.
Qed.
End lin3e101_root.

Module lin3e101_link.
Import lin3b1_jump lin3c1_entry lin3d18_frame lin3d24_leftend lin3e16_child lin3e67_step lin3e72_ind lin3e50_sweep lin3r_rules lin3r_round lin3t_round
 lin3e25_body lin3e51_wakef lin3e56_memo lin3e84_seq lin3e96_ind lin3e101_root lin3e101_hand lin3k_phi lin3s7_blk.
Definition qL (m : nat) : nat := S (lp (seqL (S m))).
Definition LamOf (m : nat) (Zc : N) : Z := tAS m - eAz (S (S m)) - Z.of_N Zc - 1.
Theorem frozen_to_sweep m Zc g2 rr : Nat.even m = false -> Fin rr ->
  16 * FF (2 * lp (seqL m) + 4) <= Z.of_N Zc + 1 ->
  (LamOf m Zc) mod 4 = 0 -> 4 <= LamOf m Zc -> LandOK (qL m) (LamOf m Zc) -> (lin3e58_hand.hcost (qL m) <= g2)%nat ->
  exists s' np, (1 <= s' <= 2 * Lp (qL m))%nat /\
    UO (qL m) t1 s' = LamOf m Zc /\ UO (qL m) t1 (s' - 1) = LamOf m Zc - 4 /\
    NF (blkS (qL m) s') /\ Z.of_nat np = tAS m - 3 * Z.of_nat s' /\
    lin3w_wipe.CHr 0inf (map N.to_nat (pinchK m) ++ lin3d24_leftend.KA) (repeat Tp (N.to_nat Zc))
      (fzB (qL m) ([S1] *> [S0]^^g2 *> rr)) -[tm]->+
    lin3e50_sweep.rden (FO (qL m - 1) t1, 2 * LpN (qL m - 1) - 3, 2)%N (ls (Lpin m) (Kpar (qL m) s' ++ [O; np]))
      ([S0]^^(g2 - lin3e58_hand.hcost (qL m)) *> rr).
Proof.
  intros Hev HF HZ HM H4 HLd Hroom.
  set (q0 := qL m) in *. set (Lam := LamOf m Zc) in *.
  assert (HFR : Fin ([S1] *> [S0]^^g2 *> rr)) by (apply (Fin_app [S1]), Fin_pow, HF).
  destruct (root_law m Zc ([S1] *> [S0]^^g2 *> rr) Hev HZ HFR) as (sf & nf & gf & Hs & Eg & En & R2).
  change (S (lp (seqL (S m)))) with q0 in Hs, Eg, R2.
  assert (EL : UO q0 t1 sf - Z.of_nat gf = Lam) by (unfold Lam, LamOf; lia).
  assert (Hq1 : (2 <= q0)%nat) by (unfold q0, qL; rewrite lp_S; lia).
  assert (Eg2 : g2 = (lin3e58_hand.hcost q0 + (g2 - lin3e58_hand.hcost q0))%nat) by lia.
  rewrite Eg2 in R2 at 1 2.
  destruct (hand_law q0 q0 sf nf gf (g2 - lin3e58_hand.hcost q0) (Lpin m) rr ltac:(lia) Hq1 Hs ltac:(rewrite EL; exact HM) ltac:(rewrite EL; exact H4)
              ltac:(rewrite EL; exact HLd)) as (s' & Hs' & E1 & E2 & HN & R3).
  rewrite EL in E1, E2.
  exists s', (npar sf nf s'). split; [clear - Hs Hs'; subst q0; lia|]. split; [exact E1|]. split; [exact E2|]. split; [exact HN|].
  split; [unfold npar; lia|].
  rewrite Eg2 at 1. eapply progress_trans; [exact R2|].
  unfold lin3e50_sweep.rden.
  rewrite LpN_eq.
  replace (2 * N.of_nat (Lp (q0 - 1)) - 3)%N with (N.of_nat (2 * Lp (q0 - 1) - 3)) by lia.
  rewrite phiFN_eq. cbn [phiF fst snd].
  exact R3.
Qed.
End lin3e101_link.

Module lin3e106_link.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d18_frame lin3e16_child lin3s7_blk lin3e25_body lin3e65_const lin3e35_kap
 lin3e55_off lin3e56_memo lin3e63_step lin3e72_ind lin3e55_chk lin3e69_stop lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e16_res lin3e21_res
 lin3e50_sweep lin3e95_wake lin3e51_vseg lin3e51_wakef lin3c3_marker lin3e106_cons lin3e106_ev lin3e84_seq lin3e77_real lin3e91_sweep lin3e72_join
 lin3e76_num lin3e70_step lin3e96_ind lin3e101_hand lin3e101_link.
Lemma tAS_oddm m : Nat.even m = false -> tAS m = tAzE (seqL m).
Proof. intro E. unfold tAS. rewrite E. reflexivity. Qed.
Lemma qL_val m : qL m = (4 * lp (seqL m) + 11)%nat.
Proof. unfold qL. rewrite lp_S. lia. Qed.
Lemma LamOf_E m g I Zc : Nat.even m = false -> Z.of_N Zc = ZcE (S m) (seqL m) g I -> LamOf m Zc = LamE (S m) (seqL m) g I.
Proof. intros Em EZ. unfold LamOf, LamE. rewrite (tAS_oddm m Em), EZ. reflexivity. Qed.
End lin3e106_link.
