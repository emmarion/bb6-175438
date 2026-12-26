From BusyCoq Require Import Individual62.
From L3 Require Import lin3e26_step lin3e33_lean.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Link.
Variables cr K UKv Av OGt PEt psiE0 cOvv CDv FFc Pcz psiO0 uEcQ ccU kap2 : Z.
Definition rbF (u : Z) : Z := reOf cr (reOf cr u).
Definition rcF (u : Z) : Z := reOf cr (256 * reOf cr u + cr).
Definition rdF (u : Z) : Z := reOf cr (rcF u).
Definition g3Z (u : Z) : Z := (Av + 1) * rbF u + OGt - 4 - K + 4 * rcF u - UKv.
Definition Psi15F (u : Z) : Z := CDv - 30 * FFc * (Av * rdF u + PEt - (g3Z u - 4)).
Definition EXF (u : Z) : Z :=
  Psi15F u + 15 * ((Av + 1) * rdF u + OGt - 3 - (Av * rdF u + PEt) + (g3Z u - 4)) + 5 * (2 * FFc + 12 * Pcz + 55).
Definition EBF (u : Z) : Z := Psi15F u - 15 * psiO0 + 15 * uEcQ.
Definition gfZ (u : Z) : Z := - 4 - K + 4 * reOf cr u - UKv - 4 - (Av * rbF u + PEt - psiE0) - cOvv.
Definition phiF (u : Z) : Z := 15 * (gfZ u - ccU) - EBF u.
Definition tauF : Z := T4 cr 0.
End Link.
