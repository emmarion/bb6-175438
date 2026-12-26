From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3s7_child lin3s8_bor.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma pow4_pos m : 4 ^ m <> 0.
Proof. apply N.pow_nonzero. lia. Qed.
Lemma div_mod_mul T X Y : X <> 0 -> Y <> 0 -> (T mod (X * Y)) / X = (T / X) mod Y.
Proof.
  intros HX HY. rewrite N.Div0.mod_mul_r by assumption.
  rewrite N.mul_comm, N.div_add by assumption.
  rewrite (N.div_small (T mod X) X) by (apply N.mod_lt; assumption). reflexivity.
Qed.
Lemma mod_pow4 x m : (1 <= m)%nat -> (x mod 4 ^ N.of_nat m) mod 4 = x mod 4.
Proof.
  intro Hm. replace (4 ^ N.of_nat m) with (4 * 4 ^ N.of_nat (m - 1)).
  2:{ rewrite <- N.pow_succ_r'. f_equal. lia. }
  rewrite N.Div0.mod_mul_r by (lia || apply pow4_pos).
  rewrite N.mul_comm, N.mod_add by lia. apply N.mod_mod. lia.
Qed.
Theorem digit_mod T X m : X <> 0 -> (1 <= m)%nat -> ((T mod (X * 4 ^ N.of_nat m)) / X) mod 4 = (T / X) mod 4.
Proof. intros HX Hm. rewrite div_mod_mul by (assumption || apply pow4_pos). apply mod_pow4, Hm. Qed.
Theorem borrowC_mod f : forall T Q, Q <> 0 -> borrowC (T mod (Q * 4 ^ N.of_nat (S f))) Q f = borrowC T Q f.
Proof.
  induction f as [|f IH]; intros T Q HQ; [reflexivity|]. cbn [borrowC].
  rewrite (digit_mod T Q (S (S f))) by (assumption || lia).
  replace (Q * 4 ^ N.of_nat (S (S f))) with (4 * Q * 4 ^ N.of_nat (S f)).
  2:{ rewrite (Nat2N.inj_succ (S f)), N.pow_succ_r'. lia. }
  rewrite (IH T (4 * Q)) by lia. reflexivity.
Qed.
Theorem patOK_mod T Q : Q <> 0 -> patOK (T mod (Q * 4 ^ 66)) Q = patOK T Q.
Proof.
  intro HQ. unfold patOK.
  replace (Q * 4 ^ 66) with (Q * 4 ^ N.of_nat 66) by reflexivity.
  rewrite (digit_mod T Q 66) by (assumption || lia).
  assert (E66 : Q * 4 ^ N.of_nat 66 = 4 * Q * 4 ^ N.of_nat 65).
  { replace (4 ^ N.of_nat 66) with (4 * 4 ^ N.of_nat 65) by reflexivity. ring. }
  rewrite E66.
  rewrite (borrowC_mod 64 T (4 * Q)) by lia. reflexivity.
Qed.
Lemma lowW_mod T h : forall k, (k <= h)%nat -> lowW (T mod 4 ^ N.of_nat (S h)) k = lowW T k.
Proof.
  induction k as [|k IH]; intro Hk; [reflexivity|]. cbn [lowW].
  replace (4 ^ N.of_nat (S h)) with (4 ^ N.of_nat (S k) * 4 ^ N.of_nat (h - k)).
  2:{ rewrite <- N.pow_add_r. f_equal. lia. }
  rewrite digit_mod by (apply pow4_pos || lia). f_equal.
  replace (4 ^ N.of_nat (S k) * 4 ^ N.of_nat (h - k)) with (4 ^ N.of_nat (S h)).
  2:{ rewrite <- N.pow_add_r. f_equal. lia. }
  apply IH. lia.
Qed.
Definition crH (D : N) : nat := N.to_nat (N.log2 (D + 7) / 2 + 1).
Theorem critb_mod P T D : critb P (T mod 4 ^ N.of_nat (S (crH D))) D = critb P T D.
Proof.
  unfold critb. fold (crH D). set (h := crH D).
  destruct (Nat.leb_spec P h) as [Hh|Hh].
  - rewrite lowW_mod by exact Hh. reflexivity.
  - rewrite lowW_mod by lia. f_equal. f_equal. f_equal. f_equal.
    replace (4 ^ N.of_nat (S h)) with (4 ^ N.of_nat h * 4 ^ N.of_nat 1) by (rewrite <- N.pow_add_r; f_equal; lia).
    apply digit_mod; [apply pow4_pos|lia].
Qed.
Definition patOKL (T Q : N) : bool := patOK (T mod (Q * 4 ^ 66)) Q.
Definition critbL (P : nat) (T D : N) : bool := critb P (T mod 4 ^ N.of_nat (S (crH D))) D.
Definition fastStepL (P : nat) (rho D : N) (b : ps) (G : N) : option (N * N * N) :=
  match isP4 G with
  | Some Lj =>
    let rho' := (rho - 2 * Lj)%N in
    let D' := Dnext b D in
    if (patOKL (3 * rho - D)%N (3 * Lj + 1)%N && isDDp b && critbL P (3 * rho' - D')%N D')%bool
    then Some ((2 * Lj)%N, (4 * rho' - D')%N, D')
    else None
  | None => None
  end.
Lemma fastStepL_eq P rho D b G : fastStepL P rho D b G = fastStep P rho D b G.
Proof.
  unfold fastStepL, fastStep, patOKL, critbL. destruct (isP4 G); [|reflexivity].
  rewrite patOK_mod by lia. rewrite critb_mod. reflexivity.
Qed.
Definition fastStep8L (P : nat) (rho D : N) (b : ps) (G : N) : option (N * N * N) :=
  match fastStepL P rho D b G with
  | Some r => Some r
  | None => match fastStepC P rho D b G with Some r => Some r | None => fastStepZ P rho D b G end
  end.
Lemma fastStep8L_eq P rho D b G : fastStep8L P rho D b G = fastStep8 P rho D b G.
Proof. unfold fastStep8L, fastStep8. rewrite fastStepL_eq. reflexivity. Qed.
