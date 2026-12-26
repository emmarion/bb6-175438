From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e23_seq.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e56_k3 lin3e56_k4 lin3e56_k5 lin3e63_inst lin3e67_inst lin3e72_ind.
From L3 Require lin3e63_step lin3e69_inst lin3e70_step lin3e71_step lin3perf_ta.
Local Open Scope Z_scope.
Definition cEqb (a b : cst) : bool :=
  (cUA a =? cUA b) && (cUB a =? cUB b) && (cCA a =? cCA b) && (cCB a =? cCB b) && (cTA a =? cTA b) && (cTB a =? cTB b) && (cKd a =? cKd b).
Lemma cEqb_eq a b : cEqb a b = true -> a = b.
Proof.
  destruct a, b. unfold cEqb. simpl. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end. subst. reflexivity.
Qed.
Definition fullEqb (a b : Lv) : bool :=
  stEqb a b && cEqb (lc a) (lc b) && N.eqb (lgSA a) (lgSA b) && Nat.eqb (lnB a) (lnB b) && Nat.eqb (lnA a) (lnA b).
Lemma fullEqb_eq a b : fullEqb a b = true -> a = b.
Proof.
  destruct a as [p1 c1 gA1 gB1 NA1 TA1 TB1 sB1 sA1 nB1 nA1], b as [p2 c2 gA2 gB2 NA2 TA2 TB2 sB2 sA2 nB2 nA2].
  unfold fullEqb, stEqb. simpl. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  match goal with H : cEqb _ _ = true |- _ => apply cEqb_eq in H; rename H into Ec end.
  repeat match goal with
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : lNeqb _ _ = true |- _ => apply lNeqb_eq in H
  end. subst. reflexivity.
Qed.
Definition setM (l : Lv) (nB nA : nat) : Lv :=
  mkLv (lp l) (lc l) (lgA l) (lgB l) (lNA l) (lTkA l) (lTkB l) (lgSB l) (lgSA l) nB nA.
Theorem seq0_eq : seqL 0 = lv3.
Proof. reflexivity. Qed.
Lemma seq1_chk : fullEqb (seqL 1) (setM lv4 0 0) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem seq1_eq : seqL 1 = setM lv4 0 0.
Proof. exact (fullEqb_eq _ _ seq1_chk). Qed.
Lemma seq2_chk : fullEqb (seqL 2) (setM lv5 0 0) = true.
Proof.
  assert (E : seqL 2 = lin3e70_step.nextE 3 (seqL 1)) by reflexivity.
  assert (Ek : lin3e63_step.kOf (setM lv4 0 0) = 486%nat) by (rewrite <- lin3e69_inst.kOf4; unfold setM, lin3e63_step.kOf; reflexivity).
  destruct lin3e71_step.real4r as (_ & HN & HL & _). rewrite E, seq1_eq, lin3perf_ta.nextE_k, (lin3perf_ta.tAzE_short 2 (setM lv4 0 0) (le_n 2) eq_refl HN HL), Ek.
  vm_cast_no_check (eq_refl true).
Qed.
Theorem seq2_eq : seqL 2 = setM lv5 0 0.
Proof. exact (fullEqb_eq _ _ seq2_chk). Qed.
Theorem seq1_fields : lp (seqL 1) = lp lv4 /\ lc (seqL 1) = lc lv4 /\ lgA (seqL 1) = lgA lv4 /\ lgB (seqL 1) = lgB lv4 /\ lNA (seqL 1) = lNA lv4 /\
  lTkA (seqL 1) = lTkA lv4 /\ lTkB (seqL 1) = lTkB lv4 /\ lgSB (seqL 1) = lgSB lv4 /\ lgSA (seqL 1) = lgSA lv4.
Proof. rewrite seq1_eq. repeat split. Qed.
