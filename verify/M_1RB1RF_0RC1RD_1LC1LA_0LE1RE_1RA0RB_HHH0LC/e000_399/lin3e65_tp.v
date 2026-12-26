From L3 Require lin3m3_ovf.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3d25_comp lin3d27_death lin3e16_child lin3e19_cert lin3e22_chk lin3e23_seq lin3e29_m3 lin3e29_p4 lin3e65_child.
From Coq Require Import List NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section TP.
Variables (p : nat) (c : cst) (K : lev) (gA0 gB0 : Z) (k : nat).
Definition GsL : N := Z.to_N (cUA c + zA p c gA0 gB0 (S k)).
Definition Fb2L : N := FbE p c gA0 gB0 k (aSZ p K GsL - 2).
Definition YgL : Z := YgZ p K GsL Fb2L 2.
Definition tpF15 (e : Z) : Z :=
  15 * (e + cO (4 * p + 11) 0 + Uout (2 * p + 4) + Kd (2 * p + 4) + 4 + Z.of_nat (debc (2 * p + 4)) + lifeSZ p K GsL
        + Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)) + 4 + cKd c - cCB c + WB p - 4 * zB p c gA0 gB0 k + 2)
  + UcR (2 * p + 4) (YgL - 8 * Z.of_nat p - 30) 4.
End TP.
