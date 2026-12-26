From L3 Require lin3e0_fastphi lin3e16_chk lin3m3_ovf.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e19_cert lin3e22_chk lin3e23_seq lin3e29_m3 lin3e16_child lin3e65_child lin3e65_tp lin3s7_blk lin3e15_psi.
From Coq Require Import List NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition KfL (p : nat) : lev :=
  let wf := blkFast (S p) (lin3e0_fastphi.LpF (S p) - 3) in
  Build_lev (Ev wf) (cellsW wf) (Z.to_N ((2 * 4 ^ Z.of_nat (S p) - 32 - 6 * Z.of_nat (p - 1)) / 3))
            (cellsW (blkFast (2 * p + 4) 0)) (N.of_nat (lin3m3_ovf.cOvN (2 * p + 4))).
Definition tpF15f p c K gA0 gB0 k (e : Z) : Z :=
  15 * (e + cO (4 * p + 11) 0 + lin3e16_chk.U16c (2 * p + 4) 4 + Z.of_nat (debc (2 * p + 4)) + lifeSZ p K (GsL p c gA0 gB0 k)
        + Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)) + 4 + cKd c - cCB c + WB p - 4 * zB p c gA0 gB0 k + 2)
  + UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4.
Lemma tpF15_f p c K gA0 gB0 k e : tpF15 p c K gA0 gB0 k e = tpF15f p c K gA0 gB0 k e.
Proof. unfold tpF15, tpF15f. rewrite lin3e16_chk.U16c_eq. change (Z.of_nat 4) with 4. lia. Qed.
