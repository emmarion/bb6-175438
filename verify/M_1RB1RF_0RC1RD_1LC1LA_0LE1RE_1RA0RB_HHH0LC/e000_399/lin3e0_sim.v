From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_cost.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Definition dchoose (P : nat) (k : N) : N :=
  N.min ((N.log2 k - 7) / 2) (N.of_nat P - 1).
Definition jcount (Fm : fam) (k : N) : N :=
  let d := dchoose (famP Fm) k in
  if Nat.leb (N.to_nat d + 1) (famP Fm) then jlbN d k else k.
Lemma LB_LBs c c' k : LBs c c' (N.to_nat k) -> LB c c' k.
Proof. intros (t & H1 & H2). exists t. split; assumption. Qed.
Definition run_eqb (x y : run) : bool := sym_eqb (fst x) (fst y) && N.eqb (snd x) (snd y).
Fixpoint runs_eqb (a b : list run) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => run_eqb x y && runs_eqb a' b'
  | _, _ => false
  end.
Definition q_eqb (a b : Q) : bool :=
  match a, b with A, A | B, B | C, C | D, D | E, E | F, F => true | _, _ => false end.
Definition rcfg_eqb (c d : rcfg) : bool :=
  let '(q, Lx, s, Rx) := c in let '(q', Lx', s', Rx') := d in
  q_eqb q q' && runs_eqb Lx Lx' && sym_eqb s s' && runs_eqb Rx Rx'.
Lemma runs_eqb_eq a b : runs_eqb a b = true -> a = b.
Proof.
  revert b. induction a as [|[x n] a IH]; intros [|[y m] b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. unfold run_eqb in H1. cbn [fst snd] in H1.
  apply andb_prop in H1 as [H3 H4]. apply sym_eqb_true in H3. apply N.eqb_eq in H4. subst.
  f_equal. apply IH. exact H2.
Qed.
Lemma rcfg_eqb_eq c d : rcfg_eqb c d = true -> c = d.
Proof.
  destruct c as [[[q Lx] s] Rx], d as [[[q' Lx'] s'] Rx']. unfold rcfg_eqb.
  intro H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply runs_eqb_eq in H2. apply runs_eqb_eq in H4. apply sym_eqb_true in H3.
  destruct q, q'; try discriminate; subst; reflexivity.
Qed.
Lemma LB_trans c1 c2 c3 a b : LB c1 c2 a -> LB c2 c3 b -> LB c1 c3 (a + b).
Proof.
  intros (t1 & H1 & E1) (t2 & H2 & E2). exists (t1 + t2). split; [lia|].
  eapply multistep_trans; eassumption.
Qed.
