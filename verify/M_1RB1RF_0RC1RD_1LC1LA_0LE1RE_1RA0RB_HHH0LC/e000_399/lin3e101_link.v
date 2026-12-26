From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e58_hand lin3w_wipe.
From L3 Require Import lin3b1_jump lin3c1_entry lin3d18_frame lin3d24_leftend lin3e16_child lin3e67_step lin3e72_ind lin3e50_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3e25_body lin3e51_wakef lin3e56_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e84_seq lin3e96_ind lin3e101_root lin3e101_hand lin3k_phi lin3s7_blk.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  pose proof (lin3c1_entry.Lp_ge5 (q0 - 1) ltac:(lia)) as H5.
  rewrite LpN_eq.
  replace (2 * N.of_nat (Lp (q0 - 1)) - 3)%N with (N.of_nat (2 * Lp (q0 - 1) - 3)) by lia.
  rewrite phiFN_eq. cbn [phiF fst snd].
  exact R3.
Qed.
