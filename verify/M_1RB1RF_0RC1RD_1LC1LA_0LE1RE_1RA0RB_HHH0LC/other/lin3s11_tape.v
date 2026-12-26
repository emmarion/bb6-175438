From BusyCoq Require BB62 Helper.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3b1_jump.
From Coq Require Import List Arith Lia NArith.
Import ListNotations.
Inductive titem : Type :=
  | TRun (r : run)
  | TReg (p0 M : nat).
Fixpoint regRuns (p0 M : nat) : list run :=
  match M with
  | O => []
  | S M' => (S0, (6 * LpN p0)%N) :: (S1, 6%N) :: regRuns (Nat.pred p0) M'
  end.
Fixpoint matI (Z : list titem) : list run :=
  match Z with
  | [] => []
  | TRun r :: Z' => r :: matI Z'
  | TReg p0 M :: Z' => regRuns p0 M ++ matI Z'
  end.
Definition scfg : Type := (rcfg * list titem)%type.
Definition appR (c : rcfg) (X : list run) : rcfg := let '(q, LL, s, RR) := c in (q, LL, s, RR ++ X).
Definition sden (c : scfg) : Q * tape := let '(c0, Z) := c in denote (appR c0 (matI Z)).
Theorem sden_eq q LL s RR Z :
  sden ((q, LL, s, RR), Z) = (q, (den LL 0inf, s, den RR (den (matI Z) 0inf))).
Proof. cbn [sden appR]. rewrite denote_eq, den_app. reflexivity. Qed.
Theorem sden_nil c : sden (c, []) = denote c.
Proof. destruct c as [[[q LL] s] RR]. cbn [sden appR matI]. rewrite app_nil_r. reflexivity. Qed.
Fixpoint trainS (p0 M : nat) (z : side) : side :=
  match M with
  | O => z
  | S M' => [S0]^^(N.to_nat (6 * LpN p0)) *> [S1]^^6 *> trainS (Nat.pred p0) M' z
  end.
Theorem regRuns_den p0 M z : den (regRuns p0 M) z = trainS p0 M z.
Proof.
  revert p0. induction M as [|M IH]; intro p0; [reflexivity|].
  cbn [regRuns den trainS]. rewrite IH. reflexivity.
Qed.
Theorem gap_pow q : (6 * LpN q + 2 = 2 ^ N.of_nat (2 * q + 3))%N.
Proof.
  pose proof (lin3e0_fastphi.LpN_q q) as H.
  replace (N.of_nat (2 * q + 3)) with (1 + 2 * N.of_nat (S q))%N by lia.
  rewrite N.pow_add_r, N.pow_mul_r. change (2 ^ 2)%N with 4%N. lia.
Qed.
Theorem regRuns_add a : forall p0 b, regRuns p0 (a + b) = regRuns p0 a ++ regRuns (p0 - a) b.
Proof.
  induction a as [|a IH]; intros p0 b; cbn [regRuns Nat.add app]; [rewrite Nat.sub_0_r; reflexivity|].
  rewrite IH. replace (Nat.pred p0 - a)%nat with (p0 - S a)%nat by lia. reflexivity.
Qed.
Definition unfold1 (Z : list titem) : option (list run * list titem) :=
  match Z with
  | [] => None
  | TRun r :: Z' => Some ([r], Z')
  | TReg _ O :: Z' => Some ([], Z')
  | TReg p0 (S M) :: Z' =>
    Some ([(S0, (6 * LpN p0)%N); (S1, 6%N)], match M with O => Z' | _ => TReg (Nat.pred p0) M :: Z' end)
  end.
Theorem unfold1_spec Z rs Z' : unfold1 Z = Some (rs, Z') -> matI Z = rs ++ matI Z'.
Proof.
  destruct Z as [|[r|p0 [|M]] Z]; cbn [unfold1]; intro H; try discriminate; injection H as <- <-; [reflexivity..|].
  destruct M as [|M]; reflexivity.
Qed.
Theorem fold1_spec p0 M Z :
  (S0, (6 * LpN (S p0))%N) :: (S1, 6%N) :: matI (TReg p0 M :: Z) = matI (TReg (S p0) (S M) :: Z).
Proof. reflexivity. Qed.
Theorem sden_unfold c Z rs Z' : unfold1 Z = Some (rs, Z') -> sden (c, Z) = sden (appR c rs, Z').
Proof.
  intro H. destruct c as [[[q LL] s] RR]. cbn [sden appR]. rewrite (unfold1_spec _ _ _ H), app_assoc. reflexivity.
Qed.
