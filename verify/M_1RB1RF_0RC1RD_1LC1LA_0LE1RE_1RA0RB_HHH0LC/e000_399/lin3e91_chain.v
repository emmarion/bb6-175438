From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_death lin3w_wipe.
From L3 Require Import lin3b1_jump lin3c3_marker lin3d25_comp lin3d26_debris lin3d27_death lin3d38_level0 lin3e65_lock lin3e35_kap lin3e63_step lin3e72_ind lin3e72_join lin3e74_cyc lin3e74_c0 lin3e76_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3e22_chk lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e56_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e78_old lin3e16_res lin3e79_room lin3e84_seq lin3e78_seq.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition DthO (n : nat) (Fb1 : N) (i cnt gd : nat) (R : side) : Q * tape :=
  lin3w_wipe.CHr (resN (LOd (S n) (seqL n) Fb1) (map (chk (S n + 2)) (seq i cnt)))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K (S n + 2)) 2)) (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^gd *> R).
Definition DthE (n : nat) (Fb1 : N) (i cnt gd : nat) (R : side) : Q * tape :=
  lin3w_wipe.CHr (resN (LE (seqL n) (FbQ (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n)) 0 Fb1 (kOf (seqL n))))
                       (map (chk (S n + 2)) (seq i cnt)))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K (S n + 2)) 2)) (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^gd *> R).
Definition Fb1R (n : nat) : N :=
  Z.to_N (lin3e23_end.Fb1Z (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n))).
Definition gfar (n : nat) (Fb0 : N) : Z := gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0.
Definition thrD (n : nat) : Z := cFS n + roomNeed (S n).
Lemma roomNeed_eq n : roomNeed n = 10 * Z.of_N (LpN (P0K (S n + 2))) + EvEK (lp (seqL n)) (lin3e23_end.x0N (S n + 2)) + 6 * Z.of_nat (lp (seqL n)) + 20.
Proof.
  destruct (memo_seq_closed n) as (_ & HN & HL & _).
  pose proof (gK_val (S n) (seqL n) ltac:(lia) HN HL (lin3e23_end.x0N (S n + 2)) 0) as E.
  unfold gK in E. unfold roomNeed. cbv zeta. change (Z.of_N 0) with 0 in E. lia.
Qed.
Lemma thrD_ge n : thrS n <= thrD n.
Proof. unfold thrD, thrS. rewrite roomNeed_eq. lia. Qed.
Lemma reg_prem n (a : N) : thrD n <= Z.of_N a ->
  cFS n <= Z.of_N a /\ Good0 (S (S n)) (seqL (S n)) (Z.to_N (Z.of_N a - cFS n)) /\
  lin3d27_death.Kd (P0K (S (S n) + 2)) + lin3d25_comp.Uout (P0K (S (S n) + 2)) + 4 <= gfar (S n) (Z.to_N (Z.of_N a - cFS n)).
Proof.
  intro H. pose proof (thrD_ge n) as T. pose proof (thr_ge n) as T2.
  assert (Hc : cFS n <= Z.of_N a) by lia.
  split; [exact Hc|]. split; [exact (proj2 (good0_iff n a Hc) ltac:(lia))|].
  apply room_all. unfold thrD in H. lia.
Qed.
Section Reg.
Variables (n : nat) (a : N) (G : nat) (X : side).
Hypothesis Ha : thrD n <= Z.of_N a.
Hypothesis HX : lin3e25_body.Fin X.
Local Notation Fb0 := (Z.to_N (Z.of_N a - cFS n)).
Local Notation P0 := (P0K (S (S n) + 2)).
Local Notation Rf := (mk6 *> [S0]^^G *> X).
Lemma Fin_Rf : lin3e25_body.Fin Rf.
Proof using HX. apply lin3e25_body.Fin_app; apply lin3e25_body.Fin_pow; exact HX. Qed.
Theorem pinch_death_e : Nat.even n = true ->
  exists gd : nat, Z.of_nat gd = gfar (S n) Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> Rf)) -[tm]->+
  DthE (S n) (Fb1R (S n)) 0 (S (kOf (seqL (S n)))) gd Rf.
Proof using Ha HX.
  intro He. destruct (reg_prem n a Ha) as (Hc & HG & Hroom).
  assert (Ho : Nat.odd (S n) = true) by (rewrite Nat.odd_succ; exact He).
  destruct (start_death_even (S n) Fb0 Rf Ho Fin_Rf HG Hroom) as (gd & Eg & R).
  exists gd. split; [exact Eg|]. exact (progress_trans _ _ _ _ (pinch_seq n a G X Hc HX) R).
Qed.
Theorem pinch_death_o : Nat.odd n = true ->
  exists gd : nat, Z.of_nat gd = gfar (S n) Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> Rf)) -[tm]->+
  DthO (S n) (Fb1R (S n)) 0 (kOf (seqL (S n))) gd Rf.
Proof using Ha HX.
  intro Ho. destruct (reg_prem n a Ha) as (Hc & HG & Hroom).
  assert (He : Nat.even (S n) = true) by (rewrite Nat.even_succ; exact Ho).
  destruct (start_death_odd (S n) Fb0 Rf He Fin_Rf HG Hroom) as (gd & Eg & R).
  exists gd. split; [exact Eg|]. exact (progress_trans _ _ _ _ (pinch_seq n a G X Hc HX) R).
Qed.
End Reg.
