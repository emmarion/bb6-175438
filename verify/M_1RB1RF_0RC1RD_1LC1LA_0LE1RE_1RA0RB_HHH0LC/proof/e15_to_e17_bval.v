(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e16_child lin3e17_word lin3e9_inv.
From L3 Require Import e0_to_e0_fastphi.
Unset Lia Cache. Unset Nia Cache.

Module lin3e17_law.
Import lin3b1_jump.
Local Open Scope N_scope.
Fixpoint cK (p : nat) : Z :=
  match p with O => 0%Z | S p' => (4 ^ Z.of_nat p' * (24 * Z.of_N (LpN (S p')) - 16) + cK p')%Z end.
Fixpoint qK (p : nat) : N := match p with O => 0 | S p' => 6 * LpN (S p') + qK p' end.
Lemma LpN_Z p : (3 * Z.of_N (LpN p) = 4 ^ Z.of_nat (S p) - 1)%Z.
Proof. pose proof (lin3z04_blk.pow_L p) as E. apply (f_equal Z.of_N) in E. rewrite N2Z.inj_pow, nat_N_Z in E. lia. Qed.
Lemma cK_closed p : (15 * cK p = 8 * 16 ^ Z.of_nat (S p) - 30 * 4 ^ Z.of_nat (S p) - 8)%Z.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [cK]. pose proof (LpN_Z (S p)) as EL.
  rewrite !Nat2Z.inj_succ in *. rewrite !Z.pow_succ_r in * by lia.
  set (a := (4 ^ Z.of_nat p)%Z) in *. set (b := (16 ^ Z.of_nat p)%Z) in *.
  assert (Eab : (b = a * a)%Z).
  { unfold a, b. change 16%Z with (4 * 4)%Z. rewrite Z.pow_mul_l. reflexivity. }
  nia.
Qed.
Lemma qK_closed p : (3 * Z.of_N (qK p) = 2 * 4 ^ Z.of_nat (S (S p)) - 32 - 6 * Z.of_nat p)%Z.
Proof.
  induction p as [|p IH]; [reflexivity|]. cbn [qK]. pose proof (LpN_Z (S p)) as EL.
  rewrite N2Z.inj_add, N2Z.inj_mul. rewrite (lin3e16_child.pow4_SZ (S (S p))). rewrite Nat2Z.inj_succ. change (Z.of_N 6) with 6%Z. lia.
Qed.
End lin3e17_law.

Module lin3e17_bval.
Import lin3e15_psi lin3e17_law.
Definition CB (q : nat) (h : nat) : Z :=
  (32 * cK (q - 1) + 2048 * 4 ^ Z.of_nat (2 * q - 3) * (Z.of_nat h + 1) + Z.of_N (qK (q - 1)) + Z.of_nat h
   + 2 * Z.of_nat q + 26)%Z.
End lin3e17_bval.
