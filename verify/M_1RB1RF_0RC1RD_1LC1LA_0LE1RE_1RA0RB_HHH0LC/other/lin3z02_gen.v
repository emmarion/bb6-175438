From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e52_even.
From L3 Require Import lin3b1_jump lin3e17_val lin3e63_step lin3e72_ind.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e22_chk lin3e23_end lin3e51_wakef lin3e56_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e84_seq lin3e91_sweep lin3e91_irr lin3e91_chain lin3e96_ind lin3e121_c0 lin3e121_ind.
Local Open Scope Z_scope.
Lemma IrrL_intro n a P q (gN : N) (p m : nat) (Fb : N) :
  p = lp (seqL (S n)) -> m = (S (S n) + 2)%nat -> Fb = Fb0of n a ->
  cFS n <= Z.of_N a -> (4 <= q)%nat ->
  Z.of_N (Fb - 4) + 4 ^ Z.of_nat q + 16 ^ Z.of_nat p <= EvEK p (lin3e23_end.x0N m) ->
  (4100 <= Fb)%N -> ((Fb - 4) mod 4 <= 2)%N -> c0cost p q (lin3e23_end.x0N m) Fb <= Z.of_N gN ->
  IrrL n a (FarE P q (N.to_nat gN)).
Proof.
  intros -> -> -> Hc Hq Hsz H1 H2 H3. cbn [IrrL]. rewrite N_nat_Z. repeat (split; [assumption|]). exact H3.
Qed.
Theorem inst_gen n P s c Kp q sp np U (gN : N) (p m : nat) (Fb g1 : N) (Pb : nat) (a : N) :
  Nat.even n = false -> swForm (SwE P s c Kp q sp np U (N.to_nat gN)) -> a = aE sp np ->
  p = lp (seqL (S n)) -> m = (S (S n) + 2)%nat -> Fb = Fb0of n a -> (2 <= q)%nat ->
  IrrL n a (FarE P q (N.to_nat gN)) -> Z.to_N (Z.of_N gN - c0cost p q (lin3e23_end.x0N m) Fb) = g1 -> (2 * p + 5 + q)%nat = Pb ->
  exists gd : nat, Z.of_nat gd = gDeath (S (S n)) (seqL (S n)) Fb (dtsN q) /\
    cfgR (ls (Lpin n) (Kp ++ [O; np])) c (enc (fst (phiF (FVE P) s))) (tc (snd (phiF (FVE P) s)) *> 0inf) -[tm]->+
    DthO (S n) (Z.to_N (Fb1I (S (S n)) (seqL (S n)) Fb (dtsN q))) 1 (kOf (seqL (S n)) - 1) gd
      (fzB Pb ([S1] *> [S0]^^(N.to_nat g1) *> lin3e52_even.fzV P 0inf)).
Proof.
  intros En (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9) -> -> -> -> Hq HI <- <-.
  destruct (pinch_irrL_run n _ P q _ (conj H1 Hq) HI) as (gd & Eg & R).
  exists gd. split; [exact Eg|].
  rewrite (DthAt_Oi (S n) _ gd _ (evS_t n En)), farS_I, N_nat_Z in R.
  exact (progress_trans _ _ _ _ (sweepE_pinch n P s c Kp q sp np U _ H1 H2 H3 H4 H5 H6 H7 H8 H9) R).
Qed.
