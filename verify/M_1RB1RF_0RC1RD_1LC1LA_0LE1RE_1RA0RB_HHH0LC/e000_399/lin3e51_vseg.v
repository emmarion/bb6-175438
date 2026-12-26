From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e48_abse.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive seg := SG (h : N) | SD (q0 m : nat).
Fixpoint dsegN (q0 m : nat) : list N := match m with O => [] | S m' => 6 * lin3e0_fastphi.LpF (q0 + m') :: dsegN q0 m' end.
Definition exps (s : seg) : list N := match s with SG h => [h] | SD q0 m => dsegN q0 m end.
Fixpoint expand (ss : list seg) : list N := match ss with [] => [] | s :: t => exps s ++ expand t end.
Lemma dtsN_dseg p : dtsN p = dsegN 0 p.
Proof. induction p as [|p IH]; [reflexivity|]. cbn [dtsN dsegN Nat.add]. rewrite IH. reflexivity. Qed.
Lemma six_L j : 6 * lin3e0_fastphi.LpF j + 2 = 2 * 4 ^ N.of_nat (S j).
Proof. rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e0_fastphi.LpN_q j). lia. Qed.
Lemma six_LZ j : (Z.of_N (6 * lin3e0_fastphi.LpF j) = 8 * 4 ^ Z.of_nat j - 2)%Z.
Proof.
  pose proof (six_L j) as H. apply (f_equal Z.of_N) in H.
  rewrite N2Z.inj_add, !N2Z.inj_mul, N2Z.inj_pow, nat_N_Z in H. change (Z.of_N 2) with 2%Z in H. change (Z.of_N 4) with 4%Z in H.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in H by lia. lia.
Qed.
Lemma six_mod j : (6 * lin3e0_fastphi.LpF j) mod 4 = 2.
Proof.
  pose proof (six_L j) as H. rewrite Nat2N.inj_succ, N.pow_succ_r' in H.
  assert (P1 : 4 ^ N.of_nat j <> 0) by (apply N.pow_nonzero; lia).
  replace (6 * lin3e0_fastphi.LpF j) with (2 + (2 * 4 ^ N.of_nat j - 1) * 4) by lia.
  rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma absI_dseg q0 m : forall I,
  (15 * absI I (dsegN q0 m) = 15 * 4 ^ Z.of_nat m * I - 8 * 4 ^ Z.of_nat q0 * (4 ^ Z.of_nat m * 4 ^ Z.of_nat m - 1) + 30 * (4 ^ Z.of_nat m - 1))%Z.
Proof.
  induction m as [|m IH]; intro I; [cbn [dsegN absI]; change (4 ^ Z.of_nat 0)%Z with 1%Z; lia|].
  cbn [dsegN absI]. rewrite IH, six_LZ, Nat2Z.inj_add, Z.pow_add_r, Nat2Z.inj_succ, Z.pow_succ_r by lia.
  set (a := (4 ^ Z.of_nat m)%Z). set (b := (4 ^ Z.of_nat q0)%Z). ring.
Qed.
Definition absIseg (q0 m : nat) (I : Z) : Z :=
  ((15 * 4 ^ Z.of_nat m * I - 8 * 4 ^ Z.of_nat q0 * (4 ^ Z.of_nat m * 4 ^ Z.of_nat m - 1) + 30 * (4 ^ Z.of_nat m - 1)) / 15)%Z.
Lemma absIseg_eq q0 m I : absIseg q0 m I = absI I (dsegN q0 m).
Proof. unfold absIseg. rewrite <- absI_dseg, Z.mul_comm. apply Z.div_mul. lia. Qed.
