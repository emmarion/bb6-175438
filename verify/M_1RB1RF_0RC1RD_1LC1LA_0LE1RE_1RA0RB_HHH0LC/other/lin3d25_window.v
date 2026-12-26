From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_comp lin3d18_frame lin3d25_comp.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition SWN (p : nat) : nat := dsum (dg (blkFast p (LpN p - 1))).
Lemma SWN_eq p : SWN p = SW p.
Proof.
  unfold SWN, SW. rewrite blkFast_eq. replace (LpN p - 1)%N with (N.of_nat (Lp p - 1)).
  - rewrite blkN_eq. reflexivity.
  - rewrite LpN_eq. pose proof (Lp_pos p). lia.
Qed.
Definition TN (P : nat) : Z := 3 * Z.of_nat P + 2 + (Z.of_nat (SWN P) - Z.of_nat P).
Lemma TN_eq P : TN P = Tthr P.
Proof. unfold TN, Tthr, e. rewrite SWN_eq. reflexivity. Qed.
Definition dN (p : nat) : Z := 2 + Z.of_nat (SWN (S p)) - Z.of_nat (SWN p).
Lemma dN_eq p : dN p = delta p.
Proof. unfold dN, delta. rewrite !SWN_eq. reflexivity. Qed.
Definition UoN (P : nat) : Z := Z.of_N (usedFN (FO P t1) (2 * LpN P - 2) (2 * LpN P - 2)).
Lemma UoN_eq P : UoN P = Uout P.
Proof.
  unfold UoN, Uout, UO. pose proof (Lp_pos P) as HL.
  assert (HF : famOK (FO P t1)) by (right; reflexivity).
  pose proof (Ul_phi (FO P t1) (2 * Lp P - 2) HF ltac:(cbn [maxS]; lia)) as HU. unfold encF in HU. cbn [phiF fst snd] in HU.
  rewrite HU. replace (2 * LpN P - 2)%N with (N.of_nat (2 * Lp P - 2)) by (rewrite LpN_eq; lia).
  rewrite usedFN_eq. lia.
Qed.
