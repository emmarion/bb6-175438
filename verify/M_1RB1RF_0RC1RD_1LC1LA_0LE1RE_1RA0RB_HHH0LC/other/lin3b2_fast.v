From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Definition cellsP (PS : list nat * tailT) : nat := (rl (enc (fst PS)) + tlen (snd PS))%nat.
Lemma usedFN_from Fm s k : usedFN Fm s k = (3 * k + N.of_nat (cellsP (phiFN Fm (s - k))) - N.of_nat (cellsP (phiFN Fm s)))%N.
Proof. reflexivity. Qed.
Lemma famOKb_sound Fm : famOKb Fm = true -> famOK Fm.
Proof.
  destruct Fm; cbn [famOKb famOK]; intro H.
  - apply orb_prop in H as [H|H]; apply tail_eqb_eq in H; auto.
  - apply orb_prop in H as [H|H]; apply tail_eqb_eq in H; auto.
  - apply Nat.leb_le. assumption.
  - apply Nat.leb_le. assumption.
Qed.
Fixpoint list_nat_eqb (a b : list nat) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Nat.eqb x y && list_nat_eqb a' b'
  | _, _ => false
  end.
Fixpoint refine5 (fuel : nat) (Fm : fam) (s g k : N) (cs : nat) : option (N * (list nat * tailT) * N) :=
  match fuel with
  | O => None
  | S f => if (k =? 0)%N then None else
           let PS := phiFN Fm (s - k) in
           let u := (3 * k + N.of_nat (cellsP PS) - N.of_nat cs)%N in
           if (u <=? g)%N then Some (k, PS, u) else refine5 f Fm s g (k - ((u - g) / 3 + 1)) cs
  end.
Lemma refine5_spec fuel : forall Fm s g k cs k' PS u, refine5 fuel Fm s g k cs = Some (k', PS, u) ->
  PS = phiFN Fm (s - k') /\ u = (3 * k' + N.of_nat (cellsP PS) - N.of_nat cs)%N.
Proof.
  induction fuel as [|f IH]; intros Fm s g k cs k' PS u H; cbn [refine5] in H; [discriminate|].
  destruct (k =? 0)%N; [discriminate|].
  destruct (_ <=? g)%N; [|eapply IH; exact H].
  injection H as <- <- <-. split; reflexivity.
Qed.
Lemma list_nat_eqb_eq a b : list_nat_eqb a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. subst. f_equal. apply IH. exact H2.
Qed.
