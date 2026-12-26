From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3s7_child lin3s8_chain lin3r13_tlaw lin3r13_train lin3r14_train.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition regState (P : nat) (rho Dv : N) (b : ps) (p0 m : nat) : N * N :=
  let T' := Z.to_N (regT P rho Dv b p0 m) in
  let Dv' := sD (wordT (P + m) T') in
  ((T' + Dv') / 3, Dv').
Lemma regState_ok P rho Dv b p0 m k rho' Dv' : InvB P rho Dv b -> (1 <= m)%nat -> (m <= S p0)%nat ->
  fsRun P rho Dv b (regGaps p0 m) = Some (k, rho', Dv') ->
  regState P rho Dv b p0 m = (rho', Dv') /\ 3 * k = gS2C p0 m + Dv - Dv' - bD b.
Proof.
  intros HI H1 H2 Hr.
  destruct (regTrain_formula _ _ _ _ _ _ _ _ _ HI H1 H2 Hr) as (E1 & _ & _ & _ & E5).
  destruct (fsRun_T _ _ _ _ _ _ _ _ HI Hr) as (_ & _ & Hle).
  pose proof (fsRun_k _ _ _ _ _ _ _ _ HI Hr) as Ek.
  replace (lastB b (regGaps p0 m)) with pDp in Ek by (destruct m; [lia|reflexivity]). cbn [bD] in Ek.
  rewrite <- gS2C_eq in Ek by exact H2.
  assert (ET : Z.to_N (regT P rho Dv b p0 m) = 3 * rho' - Dv') by (rewrite <- E1; apply N2Z.id).
  unfold regState. rewrite ET in *. rewrite E5. split; [|lia].
  f_equal. replace (3 * rho' - Dv' + Dv') with (rho' * 3) by lia. apply N.div_mul. lia.
Qed.
Lemma CInv_InvB F s LP xm rho Dv b : CInv F s (Some (LP, xm, rho, Dv, b)) ->
  isChainFam F = true /\ LP = LpN (fsP F) /\ InvB (fsP F) rho Dv b.
Proof.
  intros [(P & -> & HL & _ & HI)|(P & -> & HL & _ & HI)]; cbn; auto.
Qed.
Local Close Scope N_scope.
