From L3 Require lin3e16_child lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e19_cert lin3e9_unit lin3e26_step lin3e27_law lin3e34_link lin3e35_kap lin3e35_hcr lin3e37_lean.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation CDK ka := (CD (PK ka)).
Notation FFK ka := (lin3e16_child.FF (2 * PK ka + 3)).
Notation PczK ka := (Z.of_nat (2 * PK ka + 3)).
Notation psiO0K ka := (psi (FO (2 * (2 * PK ka + 3) + 3) tE) 0).
Notation uEcQK ka :=
  (Z.of_nat (lin3s3_fdesc.usedEndF (2 * (2 * PK ka + 3) + 3) t1) + Z.of_nat (cQ (2 * (2 * PK ka + 3) + 3))).
Notation ccUK ka := (Z.of_nat (debc (2 * PK ka + 3)) + U16' (PK ka)).
Notation EXK ka := (EXF (crK ka) (KKv ka) (UKKv ka) (AvK ka) (OGK ka) (PEK ka) (CDK ka) (FFK ka) (PczK ka)).
Notation phiK ka :=
  (phiF (crK ka) (KKv ka) (UKKv ka) (AvK ka) (OGK ka) (PEK ka) (psiE0K ka) (cOvK ka) (CDK ka) (FFK ka) (psiO0K ka) (uEcQK ka) (ccUK ka)).
Definition L1C (ka : nat) : Prop :=
  0 < ccUK ka /\ 0 <= PEK ka - psiE0K ka + cOvK ka + 4 /\
  15 * FFK ka * (m5K ka - 2 * PE8K ka) <= CDK ka /\ psiO0K ka <= uEcQK ka /\
  15 * (Z.max (Broom (P0K ka)) 4096 - 4) <=
    CDK ka - 15 * FFK ka * (m5K ka - 2 * PE8K ka) + 15 * (OGK ka - PEK ka + 4093) + 5 * (2 * FFK ka + 12 * PczK ka + 55).
