From L3 Require lin3e1b_fastphi2 lin3s10_blk.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3e0_fastphi.
From Coq Require Import List Arith NArith.
Import ListNotations.
Definition blkS (P : nat) (rho : N) : list ps :=
  if Nat.ltb 200000 P then lin3s10_blk.blkE P rho else lin3e1b_fastphi2.blkW2 P rho.
Lemma blkS_eq P rho : blkS P rho = lin3e1b_fastphi2.blkW2 P rho.
Proof. unfold blkS. destruct (Nat.ltb 200000 P); [apply lin3s10_blk.blkE_eq|reflexivity]. Qed.
Definition phiENC (P : nat) (rho : N) : list nat := (2 :: dg (blkS P rho) ++ [0])%nat.
Definition phiONC (P : nat) (s : N) : list nat :=
  if (s =? 0)%N then (2 :: 2 :: dg (blkS P (LpF P - 1)) ++ [0])%nat
  else if (s <=? LpF P)%N then (2 :: 1 :: dg (blkS P (s - 1)) ++ [0])%nat
  else (2 :: 0 :: dg (blkS P (s - LpF P - 1)) ++ [0])%nat.
Definition phiVENC (P : nat) (rho : N) : list nat * tailT := let w := blkS P rho in (vbody [] w, vtail w).
Definition phiVO_hwNC (P : nat) (s : N) : list nat * list ps :=
  if (s =? 0)%N then ([2%nat], blkS P (LpF P - 1))
  else if (s <=? LpF P)%N then ([1%nat], blkS P (s - 1)) else ([0%nat], blkS P (s - LpF P - 1)).
Definition phiVONC (P : nat) (s : N) : list nat * tailT :=
  let h := phiVO_hwNC P s in (vbody (fst h) (snd h), vtail (snd h)).
Definition phiFNC (F : fam) (s : N) : list nat * tailT :=
  match F with
  | FE P T => (phiENC P s, T)
  | FO P T => (phiONC P s, T)
  | FVE P => phiVENC P s
  | FVO P => phiVONC P s
  end.
Lemma phiENC_eq P rho : phiENC P rho = lin3e1b_fastphi2.phiENW2 P rho.
Proof. unfold phiENC, lin3e1b_fastphi2.phiENW2. rewrite blkS_eq. reflexivity. Qed.
Lemma phiONC_eq P s : phiONC P s = lin3e1b_fastphi2.phiONW2 P s.
Proof. unfold phiONC, lin3e1b_fastphi2.phiONW2. rewrite !blkS_eq. reflexivity. Qed.
Theorem phiFNC_eq F s : phiFNC F s = lin3e1b_fastphi2.phiFNW2 F s.
Proof.
  destruct F as [P T|P T|P|P]; cbn [phiFNC lin3e1b_fastphi2.phiFNW2].
  - rewrite phiENC_eq. reflexivity.
  - rewrite phiONC_eq. reflexivity.
  - unfold phiVENC, lin3e1b_fastphi2.phiVENW2. rewrite blkS_eq. reflexivity.
  - unfold phiVONC, phiVO_hwNC, lin3e1b_fastphi2.phiVONW2, lin3e1b_fastphi2.phiVO_hwNW2. rewrite !blkS_eq. reflexivity.
Qed.
Lemma blkS_fast P rho : blkS P rho = blkFast P rho.
Proof. rewrite blkS_eq, lin3e1b_fastphi2.blkW2_eq. apply blkW_fast. Qed.
