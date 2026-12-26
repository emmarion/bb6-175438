From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia ZArith Bool.
Import ListNotations.
Inductive rt := Tp | T0 | T1.
Definition rc (x : rt) : list Sym := match x with Tp => [0] | T0 => [1;1;1] | T1 => [0;1;1;1] end.
Fixpoint rs (R : list rt) (r : side) : side := match R with [] => r | x :: R' => rc x *> rs R' r end.
Fixpoint ls (l : side) (L : list nat) : side := match L with [] => l | t :: L' => ls l L' <* [1]^^t <* [0] end.
Definition base l0 n := l0 <* [1]^^n <* [0;0].
Definition tl0 (X : list rt) := match X with T1 :: X' => T0 :: X' | Tp :: X' => X' | _ => X end.
Definition nz (X : list rt) := match X with T0 :: _ => false | _ => true end.
Lemma rs_app A B r : rs (A ++ B) r = rs A (rs B r).
Proof. induction A as [|x A IH]; cbn [app rs]; [reflexivity | rewrite IH; reflexivity]. Qed.
Lemma rs_repP m R r : rs (repeat Tp m ++ R) r = [0]^^m *> rs R r.
Proof. induction m as [|m IH]; cbn [repeat app rs rc lpow]; [reflexivity | rewrite IH; reflexivity]. Qed.
Lemma zeros_snoc m (r : side) : [0]^^m *> 0 >> r = 0 >> [0]^^m *> r.
Proof.
  change (0 >> r) with ([0] *> r). change (0 >> [0]^^m *> r) with ([0] *> [0]^^m *> r).
  rewrite <- !Str_app_assoc, lpow_shift. reflexivity.
Qed.
Lemma desc m : forall l r, l <* [1]^^m {{C}}> [1;0] *> r -[tm]->* l {{C}}> [1;0] *> [0]^^m *> r.
Proof.
  induction m as [|m IH]; intros l r.
  - apply evstep_refl.
  - eapply evstep_trans.
    + apply (c_desc (l <* [1]^^m) r).
    + eapply evstep_trans.
      * apply (IH l (0 >> r)).
      * rewrite zeros_snoc. apply evstep_refl.
Qed.
Definition wstep (t : nat) (R : list rt) := repeat Tp (t - 2) ++ T1 :: tl0 R.
Fixpoint walk (L : list nat) (R : list rt) : option (list rt) :=
  match L with
  | [] => Some R
  | t :: L' => if (2 <=? t) && nz R then walk L' (wstep t R) else None
  end.
