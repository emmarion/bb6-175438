(* The number of index values of a register of p letters as a power of four, and the word of a register one letter longer. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith ZArith Lia.
From L3 Require register_jump.
Import register_jump.
Local Open Scope N_scope.
(* THE POWER OF FOUR that measures a size q. The name is sealed, so lia and cbn see one letter; p4_eq opens it. *)
Definition p4 (q : nat) : Z := (4 ^ Z.of_nat q)%Z.
Lemma p4_eq q : p4 q = (4 ^ Z.of_nat q)%Z. Proof. reflexivity. Qed.
#[global] Opaque p4.
Lemma fourS q : p4 (S q) = (4 * p4 q)%Z.
Proof. rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma four_pos q : (0 < p4 q)%Z.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg; lia. Qed.
Lemma p4plus p q : p4 (p + q)%nat = (p4 p * p4 q)%Z.
Proof. rewrite !p4_eq, Nat2Z.inj_add, Z.pow_add_r by lia. reflexivity. Qed.
Lemma compare_p4 p q : (p <= q)%nat -> (p4 p <= p4 q)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r; lia. Qed.
Lemma p4_div p q : (p <= q)%nat -> exists t, p4 q = (t * p4 p)%Z.
Proof. intro H. exists (p4 (q - p)). rewrite <- p4plus. f_equal. lia. Qed.
Lemma p4_pred q : (1 <= q)%nat -> p4 q = (4 * p4 (q - 1))%Z.
Proof. intro H. rewrite <- fourS. f_equal. lia. Qed.
Lemma pow4_lin n : (3 * Z.of_nat n + 1 <= p4 n)%Z.
Proof. induction n as [|n IH]; [change (p4 0) with 1%Z; lia|]. rewrite fourS. lia. Qed.
(* THE LAW OF L: the number of index values of a register of p letters, in nat and in N. *)
Lemma Lp_Z p : (3 * Z.of_nat (register_round.Lp p) = p4 (S p) - 1)%Z.
Proof. induction p as [|p IH]; [reflexivity|]. rewrite fourS. cbn [register_round.Lp]. lia. Qed.
Lemma LpN_Z p : (3 * Z.of_N (LpN p) = p4 (S p) - 1)%Z.
Proof. rewrite <- Lp_Z, LpN_eq. lia. Qed.
Lemma L_A p : (3 * Z.of_N (LpN p) = 4 * p4 p - 1)%Z.
Proof. rewrite <- fourS. apply LpN_Z. Qed.
