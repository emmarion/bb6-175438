From L3 Require Import d18_to_d26_hand.
From L3 Require Import d0_to_e18_cycle e15_to_e17_bval e35_to_e702_origin e9_to_e16_pi r_to_t_count.
From BusyCoq Require Import Individual62.
From Coq Require Import List Arith Lia NArith ZArith Znumtheory Zpow_facts Bool.
From L3 Require lin3b1_jump lin3e35_kap lin3e16_child.
Import lin3t_round lin3b1_jump lin3r20_jumpc lin3e9_unit lin3e17_law lin3e17_bval lin3e27_merge lin3e35_kap lin3e35_cst lin3e35_wok lin3e35_size.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope Z_scope.
Lemma offR_true q : offR (FO q t1) (regN true) = (LpN q + 1)%N.
Proof. reflexivity. Qed.
Theorem Ez_exact q K :
  PEc q K + (4 * Z.of_nat (2 * q + 2) + 8) - OGc q K
  = Cw q true + 3 * Z.of_N (LpN q) - Z.of_N (qK (q - 1)) - 2 * Z.of_nat q - 11.
Proof.
   unfold PEc, OGc, CB. rewrite offR_true.
  generalize (4 ^ Z.of_nat (q - 1)), (4 ^ Z.of_nat (2 * q - 3)), (Cw q true), (lin3e17_law.cK (q - 1)), (Z.of_N (qK (q - 1))).
  intros a b cw ck qk. lia.
Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := PK ka.
Notation Kv := (KR P).
Notation UKv := (lin3d27_death.tollL P).
Notation OGv := (OGc (S P) (KR P)).
Notation PEv := (PEc (S P) (KR P)).
Notation PE8v := (4 * Z.of_nat (2 * S P + 2) + 8).
Lemma P_ka : (4 * ka + 30 <= P)%nat.
Proof. pose proof (P_l ka Hk) as EP. fold P in EP. pose proof (LpN_lin (ka - 1)) as Hl. fold (lK ka) in Hl. lia. Qed.
Theorem Br_K : 3 * (PEv + PE8v - OGv + Kv + UKv + 8) = 96 * 4 ^ Z.of_nat P - 45 * Z.of_nat P - 78.
Proof.
  pose proof P_ka as HPk. pose proof (Ez_exact (S P) Kv) as E0. replace (S P - 1)%nat with P in E0 by lia.
  unfold P in E0. rewrite (Cw_K ka Hk) in E0. fold P in E0.
  pose proof (KR_K ka Hk) as EK. pose proof (UK_K ka Hk) as EU. fold P in EK, EU.
  pose proof (lin3e17_law.qK_closed P) as EQ. pose proof (LpN_Z P) as EL. pose proof (LpN_Z (S P)) as EL'.
  pose proof (lin3e16_child.pow4_SZ P) as Ep1. pose proof (lin3e16_child.pow4_SZ (S P)) as Ep2. lia.
Qed.
End Kappa.
