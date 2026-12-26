From BusyCoq Require BB62 Helper.
From L3 Require lin3e51_blife lin3e52_even.
From L3 Require Import lin3b1_jump lin3c3_marker lin3d24_leftend lin3e65_lock lin3e63_step lin3e72_ind lin3e76_res lin3e36_res lin3e50_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3e23_seq lin3e25_body lin3e51_wakef lin3e56_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e84_seq lin3e77_real lin3e91_sweep lin3e91_chain.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Lpin (n : nat) : side := ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Inductive far : Type :=
| FarO (P : nat)
| FarE (P q g : nat)
| FarI (Pb : nat) (g' : N) (P : nat).
Definition farS (f : far) : side :=
  match f with
  | FarO P => mk6 *> [S0]^^0 *> XO P
  | FarE P q g => mk6 *> [S0]^^0 *> XE P q g
  | FarI Pb g' P => fzB Pb ([S1] *> [S0]^^(N.to_nat g') *> lin3e52_even.fzV P 0inf)
  end.
Definition PinF (f : far) : Prop :=
  match f with
  | FarO P => (2 <= P)%nat
  | FarE P q g => (1 <= P)%nat /\ (2 <= q)%nat
  | FarI _ _ _ => False
  end.
Inductive swd : Type :=
| SwO (P : nat) (s c : N)
| SwE (P s c : nat) (Kp : list nat) (q sp np : nat) (U : list nat) (g : nat).
Definition swCfg (n : nat) (d : swd) : Q * tape :=
  match d with
  | SwO P s c => lin3e50_sweep.rden (FVO P, s, c) (Lpin n) 0inf
  | SwE P s c Kp q sp np U g =>
      cfgR (ls (Lpin n) (Kp ++ [O; np])) c (enc (fst (phiF (FVE P) s))) (tc (snd (phiF (FVE P) s)) *> 0inf)
  end.
Definition swForm (d : swd) : Prop :=
  match d with
  | SwO P s c => (2 <= P)%nat /\ (1 <= s)%N /\ (s <= 2 * LpN P)%N
  | SwE P s c Kp q sp np U g =>
      (1 <= P)%nat /\ (s <= Lp P - 1)%nat /\ Forall (le 2%nat) Kp /\ (2 <= q)%nat /\ (sp <= 2 * Lp q)%nat /\
      Forall (fun x => (x <= 1)%nat) U /\ lin3e52_even.fwK Kp = enc (2%nat :: U ++ [1%nat]) /\ phiO q sp = 2%nat :: U ++ [0%nat] /\
      (3 * S s + c + lin3e51_blife.clO q sp = 2 + (3 * sp + 21 + 8 * Lp (q - 1) + 4 * (q - 1) + g))%nat
  end.
Definition Fb0of (n : nat) (a : N) : N := Z.to_N (Z.of_N a - cFS n).
Lemma Fb0of_eq n a : Fb0of n a = Z.to_N (Z.of_N a - cFS n).
Proof. reflexivity. Qed.
Definition DthAt (m : nat) (Fb1 : N) (irr : bool) (gd : nat) (R : side) : Q * tape :=
  if Nat.even m
  then DthO m Fb1 (if irr then 1 else 0) (if irr then kOf (seqL m) - 1 else kOf (seqL m)) gd R
  else DthE m Fb1 (if irr then 1 else 0) (if irr then kOf (seqL m) else S (kOf (seqL m))) gd R.
Definition FbStop (m : nat) (Fb1 : N) : N :=
  FbQ (lp (seqL m)) (lc (seqL m)) (KfL (lp (seqL m))) (S m + 2) (lgA (seqL m)) (lgB (seqL m)) 0 Fb1 (kOf (seqL m)).
Definition Lres (m : nat) (Fb1 : N) : side :=
  if Nat.even m then LOd (S m) (seqL m) Fb1 else LE (seqL m) (FbStop m Fb1).
Definition nnL (m : nat) : nat :=
  if Nat.even m then (kOf (seqL m) - i0K (S m + 2) - 1)%nat else (kOf (seqL m) - i0K (S m + 2))%nat.
Definition specL (m : nat) (Fb1 : N) : option (lin3e50_sweep.rst * N) :=
  if Nat.even m then specO (S m) (seqL m) Fb1 else specE (seqL m) (FbStop m Fb1).
Lemma Fin_farS f : PinF f -> exists X, lin3e25_body.Fin X /\ farS f = mk6 *> [S0]^^0 *> X.
Proof.
  destruct f as [P|P q g|Pb g' P]; cbn [PinF farS]; intro H; [| |contradiction].
  - exists (XO P). split; [apply Fin_XO|reflexivity].
  - exists (XE P q g). split; [apply Fin_XE|reflexivity].
Qed.
Lemma DthAt_Er m Fb1 gd R : Nat.even m = false -> DthAt m Fb1 false gd R = DthE m Fb1 0 (S (kOf (seqL m))) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma DthAt_Or m Fb1 gd R : Nat.even m = true -> DthAt m Fb1 false gd R = DthO m Fb1 0 (kOf (seqL m)) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma DthAt_Ei m Fb1 gd R : Nat.even m = false -> DthAt m Fb1 true gd R = DthE m Fb1 1 (kOf (seqL m)) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma DthAt_Oi m Fb1 gd R : Nat.even m = true -> DthAt m Fb1 true gd R = DthO m Fb1 1 (kOf (seqL m) - 1) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma evS_f n : Nat.even n = true -> Nat.even (S n) = false.
Proof. intro H. rewrite Nat.even_succ. unfold Nat.odd. rewrite H. reflexivity. Qed.
Lemma evS_t n : Nat.even n = false -> Nat.even (S n) = true.
Proof. intro H. rewrite Nat.even_succ. unfold Nat.odd. rewrite H. reflexivity. Qed.
Lemma farS_I Pb g' P : farS (FarI Pb g' P) = fzB Pb ([S1] *> [S0]^^(N.to_nat g') *> lin3e52_even.fzV P 0inf).
Proof. reflexivity. Qed.
