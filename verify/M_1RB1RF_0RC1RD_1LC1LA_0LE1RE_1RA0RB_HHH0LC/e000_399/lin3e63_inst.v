From L3 Require lin3e25_memo2.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e23_seq lin3e56_memo lin3e56_k3 lin3e63_step.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Fixpoint lNeqb (a b : list N) : bool :=
  match a, b with [], [] => true | x :: a', y :: b' => N.eqb x y && lNeqb a' b' | _, _ => false end.
Lemma lNeqb_eq a : forall b, lNeqb a b = true -> a = b.
Proof.
  induction a as [|x a IH]; intros [|y b] H; try discriminate; [reflexivity|].
  cbn [lNeqb] in H. apply andb_prop in H as [H1 H2]. apply N.eqb_eq in H1. rewrite H1, (IH b H2). reflexivity.
Qed.
Definition cEqb (a b : cst) : bool :=
  (cUA a =? cUA b)%Z && (cUB a =? cUB b)%Z && (cCA a =? cCA b)%Z && (cCB a =? cCB b)%Z && (cTA a =? cTA b)%Z &&
  (cTB a =? cTB b)%Z && (cKd a =? cKd b)%Z.
Lemma cEqb_eq a b : cEqb a b = true -> a = b.
Proof.
  destruct a, b. unfold cEqb. simpl. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H end. subst. reflexivity.
Qed.
Definition lvEqb (a b : Lv) : bool :=
  Nat.eqb (lp a) (lp b) && cEqb (lc a) (lc b) && (lgA a =? lgA b)%Z && (lgB a =? lgB b)%Z && (lNA a =? lNA b)%Z &&
  lNeqb (lTkA a) (lTkA b) && lNeqb (lTkB a) (lTkB b) && N.eqb (lgSB a) (lgSB b) && N.eqb (lgSA a) (lgSA b) &&
  Nat.eqb (lnB a) (lnB b) && Nat.eqb (lnA a) (lnA b).
Lemma lvEqb_eq a b : lvEqb a b = true -> a = b.
Proof.
  destruct a, b. unfold lvEqb. simpl. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : cEqb _ _ = true |- _ => apply cEqb_eq in H
  | H : lNeqb _ _ = true |- _ => apply lNeqb_eq in H
  end. subst. reflexivity.
Qed.
Definition tp2 : N := nth 57 lin3e25_memo2.TkA 0%N.
Definition gA2 : Z := (cUA (cstF 58) - 804)%Z.
Definition gB2 : Z := 2216%Z.
Definition NA2 : Z := (WB 58 - 2)%Z.
Definition gSB2 : N := Z.to_N (WA 58 - cCA (cstF 58) - 3 * zA 58 (cstF 58) gA2 gB2 0).
Definition TkB2 : list N := [2%N; Z.to_N (Z.of_N gSB2 - gB2 - 50); 2%N; Z.to_N (Z.of_N tp2 - 183)].
Definition lv2 : Lv := mkLv 58 (cstF 58) gA2 gB2 NA2 [2%N; tp2] TkB2 gSB2 (Z.to_N NA2) 13 8.
Lemma chk2 : lvChk 64 [] lv2 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma gSA2 : Z.of_N (lgSA lv2) = lNA lv2.
Proof. vm_compute. reflexivity. Qed.
Theorem st2 : lvSt lv2 /\ SideL lv2.
Proof. exact (base 64 lv2 chk2 gSA2). Qed.
Definition tp3 : N := nth 1 lin3e25_memo2.TkA 0%N.
Definition par23 : Par := mkPar tp3 24 20.
Lemma chk23 : lvChk 64 (lvTab lv2) (nextLv par23 lv2) = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem st3t : lvSt (nextLv par23 lv2) /\ SideL (nextLv par23 lv2).
Proof. exact (step 64 par23 lv2 (proj1 st2) (proj2 st2) chk23). Qed.
Lemma eqb23 : lvEqb (nextLv (mkPar tp3 34 30) lv2) lv3 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem eq23 : nextLv (mkPar tp3 34 30) lv2 = lv3.
Proof. exact (lvEqb_eq _ _ eqb23). Qed.
Lemma par_irrel t a b a' b' l : lvSt (nextLv (mkPar t a b) l) /\ SideL (nextLv (mkPar t a b) l) ->
  lvSt (nextLv (mkPar t a' b') l) /\ SideL (nextLv (mkPar t a' b') l).
Proof. exact (fun H => H). Qed.
Theorem st3_2 : lvSt lv3 /\ SideL lv3.
Proof. rewrite <- eq23. exact (par_irrel tp3 24 20 34 30 lv2 st3t). Qed.
