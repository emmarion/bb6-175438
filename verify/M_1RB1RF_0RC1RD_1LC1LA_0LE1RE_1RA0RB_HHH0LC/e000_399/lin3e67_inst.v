From L3 Require lin3d16_seeds.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3e23_seq lin3e56_memo lin3e56_k3 lin3e56_k4 lin3e63_step lin3e63_inst lin3e65_const lin3e67_step lin3e67_lock.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition stEqb (a b : Lv) : bool :=
  Nat.eqb (lp a) (lp b) && (lgA a =? lgA b) && (lgB a =? lgB b) && (lNA a =? lNA b) &&
  lNeqb (lTkA a) (lTkA b) && lNeqb (lTkB a) (lTkB b) && N.eqb (lgSB a) (lgSB b).
Lemma stEqb_st a b : stEqb a b = true -> lvSt a -> lvSt b.
Proof.
  destruct a, b. unfold stEqb, lvSt. simpl. intro H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H as [H ?] end.
  repeat match goal with
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : N.eqb _ _ = true |- _ => apply N.eqb_eq in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H
  | H : lNeqb _ _ = true |- _ => apply lNeqb_eq in H
  end. subst. exact (fun x => x).
Qed.
Lemma side_num l : SideL l -> NumL l.
Proof. intros ((H1 & H2 & H3 & H4 & _) & _). repeat split; assumption. Qed.
Lemma eq34o : stEqb (nextO 2 lv3) lv4 = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Definition lockedB (m0 : nat) (l : Lv) : bool :=
  Nat.eqb (S (lp l)) (lin3d16_seeds.pk (S m0)) && (lgB l =? gBk m0) && (lgA l - cUA (lc l) =? zAk m0).
Lemma lockedB_ok m0 l : lockedB m0 l = true -> LockedL m0 l.
Proof.
  unfold lockedB, LockedL. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.eqb_eq in H1. apply Z.eqb_eq in H2. apply Z.eqb_eq in H3. auto.
Qed.
Lemma locked3 : LockedL 1 lv3. Proof. apply lockedB_ok. vm_cast_no_check (eq_refl true). Qed.
Lemma locked4 : LockedL 2 lv4. Proof. apply lockedB_ok. vm_cast_no_check (eq_refl true). Qed.
