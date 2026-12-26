From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e23_end.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3c3_marker lin3d38_level0 lin3e22_chk lin3e23_body lin3e25_body lin3e65_const lin3e65_lock lin3e69_lci.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e67_step lin3e70_step lin3e72_ind lin3e74_cyc lin3e72_join lin3e74_c0 lin3e74_run lin3e84_odd lin3e84_even.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pinchK (n : nat) : list N := skipn 2 (lTkA (seqL (S n))).
Definition tAS (n : nat) : Z := if Nat.even n then tAz (seqL n) else tAzE (seqL n).
Definition tpS (n : nat) : Z := tAS n + eBz (S (S n)) - eAz (S (S n)).
Definition cFS (n : nat) : Z :=
  tAS n + 8 * LN_ (lp (seqL (S n))) - 3 * Z.of_nat (lp (seqL (S n))) + 178 * aL (S (S n)) + 53.
Definition thrS (n : nat) : Z :=
  cFS n + EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2)) + 6 * Z.of_nat (lp (seqL (S n))) + 20.
Lemma lp_S n : lp (seqL (S n)) = (4 * lp (seqL n) + 10)%nat.
Proof. cbn [seqL]. destruct (Nat.even n); reflexivity. Qed.
Lemma odd_S n : Nat.even n = true -> Nat.odd (S n) = true.
Proof. intro H. rewrite Nat.odd_succ. exact H. Qed.
Lemma even_S n : Nat.even n = false -> Nat.even (S n) = true /\ (2 <= S n)%nat.
Proof.
  intro H. split.
  - rewrite Nat.even_succ. unfold Nat.odd. rewrite H. reflexivity.
  - destruct n as [|n]; [discriminate | lia].
Qed.
Theorem pinch_seq n (a : N) (G : nat) X : cFS n <= Z.of_N a -> Fin X ->
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  lin3e23_end.Start (lp (seqL (S n))) (map N.to_nat (lTkA (seqL (S n))))
    (Z.to_N (lin3e23_end.G0Z (lp (seqL (S n))) (KfL (lp (seqL (S n)))) (S (S n) + 2))) (Z.to_N (Z.of_N a - cFS n))
    (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. rewrite (G0_seq (S n)). pose proof (memo_seq_closed n) as HR.
  unfold cFS, tAS, pinchK in *. rewrite lp_S in *. cbn [seqL] in *.
  destruct (Nat.even n) eqn:En.
  - exact (pinch_odd (S n) (seqL n) ltac:(lia) (odd_S n En) HR a G X Ha HX).
  - destruct (even_S n En) as [He H2].
    exact (pinch_even (S n) (seqL n) H2 He HR a G X Ha HX).
Qed.
Theorem top_token n : lTkA (seqL (S n)) = 2%N :: Z.to_N (tpS n) :: pinchK n.
Proof.
  unfold pinchK, tpS, tAS. cbn [seqL]. destruct (Nat.even n); reflexivity.
Qed.
Theorem good0_iff n (a : N) : cFS n <= Z.of_N a ->
  (Good0 (S (S n)) (seqL (S n)) (Z.to_N (Z.of_N a - cFS n)) <-> thrS n <= Z.of_N a).
Proof.
  intro Ha. pose proof (memo_seq_closed (S n)) as HR.
  destruct (EV0_bd (S (S n)) (seqL (S n)) ltac:(lia) HR (na_seq (S n))) as [EB _].
  pose proof HR as (_ & HN & HL & _).
  pose proof (Q_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as QB.
  assert (P1 : 1 <= 4 ^ Z.of_nat (lp (seqL (S n)))) by (apply (Z.pow_le_mono_r 4 0); lia).
  unfold Good0, thrS.
  set (ev := EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2))) in *.
  set (qq := 16 ^ Z.of_nat (lp (seqL (S n)))) in *. set (pp := 4 ^ Z.of_nat (lp (seqL (S n)))) in *.
  clearbody ev qq pp. split; [intros [H1 H2] | intro H; split]; lia.
Qed.
Lemma pinchK_odd n : Nat.even n = true ->
  pinchK n = deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n)) ++ lTkA (seqL n).
Proof. intro E. unfold pinchK. cbn [seqL]. rewrite E. reflexivity. Qed.
Lemma pinchK_even n : Nat.even n = false ->
  pinchK n = [2%N; reTokE (seqL n)] ++ deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n)) ++ lTkA (seqL n).
Proof. intro E. unfold pinchK. cbn [seqL]. rewrite E. reflexivity. Qed.
Lemma cFS_odd n : Nat.even n = true ->
  cFS n = tAz (seqL n) + 8 * LN_ (4 * lp (seqL n) + 10) - 3 * Z.of_nat (4 * lp (seqL n) + 10) + 178 * aL (S (S n)) + 53.
Proof. intro E. unfold cFS, tAS. rewrite lp_S, E. reflexivity. Qed.
Lemma cFS_even n : Nat.even n = false ->
  cFS n = tAzE (seqL n) + 8 * LN_ (4 * lp (seqL n) + 10) - 3 * Z.of_nat (4 * lp (seqL n) + 10) + 178 * aL (S (S n)) + 53.
Proof. intro E. unfold cFS, tAS. rewrite lp_S, E. reflexivity. Qed.
Lemma thr_ge n : cFS n <= thrS n.
Proof.
  pose proof (memo_seq_closed (S n)) as HR.
  destruct (EV0_bd (S (S n)) (seqL (S n)) ltac:(lia) HR (na_seq (S n))) as [EB _].
  pose proof HR as (_ & HN & HL & _).
  pose proof (Q_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as QB.
  unfold thrS.
  set (ev := EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2))) in *.
  set (qq := 16 ^ Z.of_nat (lp (seqL (S n)))) in *. clearbody ev qq. lia.
Qed.
