From L3 Require Import c2_to_c9_glue d18_to_d26_hand d25_to_s5_absorb e9_to_e16_pi r_to_t_count.
From L3 Require lin3r13_tlaw.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3k_phi lin3b1_jump.
Import lin3t_round lin3k_phi lin3b1_jump lin3m3_child lin3r13_psi lin3e16_pi.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition cO (P : nat) (s : N) : Z := Z.of_nat (rl (enc (phiON P s))).
Definition cE (P : nat) (rho : N) : Z := Z.of_nat (rl (enc (phiEN P rho))).
Lemma cellsFN_O P s : Z.of_nat (cellsFN (FO P tE) s) = cO P s.
Proof. unfold cellsFN, cO. cbn [phiFN fst snd tlen tc length]. rewrite Nat.add_0_r. reflexivity. Qed.
Lemma cellsFN_E P s : Z.of_nat (cellsFN (FE P tE) s) = cE P s.
Proof. unfold cellsFN, cE. cbn [phiFN fst snd tlen tc length]. rewrite Nat.add_0_r. reflexivity. Qed.
Import lin3r_rules lin3c2_coll lin3c2_phi lin3d27_death.
(* The number of cells swept from an overflowed parent of width S P
   by the register that runs out in front of it. *)
Definition debc (P : nat) : nat := match dsweep (entryWord (S P)) tE with Some (_, _, c) => c | None => O end.
Lemma debc_eq P : (1 <= P)%nat -> dsweep (Vpl (S P)) tE = Some (enc (phiO P (2 * Lp P - 2)), tE, debc P).
Proof.
  intro H. destruct (child7_plain P tE H (or_introl eq_refl)) as [c E]. unfold debc. rewrite entryWord_eq, E. reflexivity.
Qed.
Lemma LpN_Z6 p : 6 * Z.of_N (LpN p) = 2 * 4 ^ Z.of_nat (S p) - 2.
Proof. pose proof (lin3r13_tlaw.LpN_Z p). lia. Qed.
Lemma pow4_SZ n : 4 ^ Z.of_nat (S n) = 4 * 4 ^ Z.of_nat n.
Proof. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Definition FF (P : nat) : Z := 4 ^ Z.of_nat (P + 2).
(* What the overflowed parent costs its child besides the cells swept. *)
Definition U16 (P : nat) : Z := tollL P + 4.
Lemma U16_nonneg P : 4 <= U16 P.
Proof.
  unfold U16. pose proof (toll_nonneg P). lia.
Qed.
Lemma WOv_D7 Pb X : lin3m2_ahalf.WOv Pb *> X = D7 (Vpl Pb) (tc tE *> X).
Proof. unfold D7, lin3m2_ahalf.WOv, Vpl, WP. rewrite rs_flat, Str_app_assoc. reflexivity. Qed.
(* The child of the register rho of width S P in front of an overflowed
   parent: it leaves the gap, sweeps the parent and falls through the
   regular train. It becomes the register of width 2P+3 at index t. It has settled in the first c cells
   behind the train; value and gap fall by c alike, and the token 3 t + inc does not see c. *)
Definition Child (P : nat) (rho gbc t inc c : N) : Prop :=
  let Q := (2 * P + 3)%nat in
  (t <= 2 * LpN Q)%N /\ Z.of_N c <= 4 * Z.of_nat Q + 4 /\
  (forall l n G g r, Z.of_nat G + 4 = Z.of_nat (debc P) + U16 P + Z.of_N c + Z.of_nat g ->
    cfgR l n (enc (phiEN (S P) rho)) (tc tE *> [S0]^^(N.to_nat gbc) *> lin3m2_ahalf.WOv (S P) *> [S0]^^G *> r)
    -[tm]->+ cfgR l (N.to_nat inc + n) (enc (phiON Q t)) (tc t1 *> [S0]^^g *> r)) /\
  15 * (psi (FO Q tE) t + Z.of_N c) =
    22 * FF P ^ 2 - 120 * (Z.of_nat P + 3) * (FF P + 1) - 67 - 30 * FF P * (psi (FE (S P) tE) rho - Z.of_N gbc) /\
  3 * (Z.of_N inc + cO Q t) = 3 * cE (S P) rho + 3 * Z.of_N gbc + 3 * Z.of_N c + 2 * FF P + 12 * Z.of_nat P + 43.
Lemma psiE_cells Pb rho : psi (FE Pb tE) rho = 3 * Z.of_N rho - cE Pb rho.
Proof. unfold psi. rewrite cellsFN_E. reflexivity. Qed.
Lemma psiO_cells q s : psi (FO q tE) s = 3 * Z.of_N s - cO q s.
Proof. unfold psi. rewrite cellsFN_O. reflexivity. Qed.
