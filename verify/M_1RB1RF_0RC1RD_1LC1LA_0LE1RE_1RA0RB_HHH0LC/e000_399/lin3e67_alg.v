From L3 Require lin3m3_ovf.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3d25_comp lin3d27_death lin3e16_child lin3e19_cert lin3s7_blk lin3e17_abs lin3e17_val lin3e22_chk lin3e23_seq lin3e29_first lin3e29_chain lin3e29_m3 lin3e65_child lin3e65_tp lin3e67_pre.
From Coq Require Import List NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition LkC (p : nat) (c : cst) (K : lev) : Z :=
  3 * (2 * Z.of_N (cwF K) + 2 * cUA c - 2 * WA p + 2 * cCA c - 2 * cKd c + Z.of_N (absQ (6 * LpN p - 4) (dtsN p)) + Z.of_N (6 * LpN p + qKv K)
       - Z.of_N (cellsW (blkFast (2 * p + 5) 0)) - cO (4 * p + 11) 0 - Uout (2 * p + 4) - Kd (2 * p + 4)
       - Z.of_nat (debc (2 * p + 4)) - Z.of_nat (lin3m3_ovf.cOvN (2 * p + 5)))
  + 2 * FF (2 * p + 4) + 60 * Z.of_nat p + 262.
Theorem lock_alg p c K gA0 gB0 k : (1 <= p)%nat -> kOK p K = true ->
  0 <= cUA c + zA p c gA0 gB0 (S k) ->
  cKd c <= eEnd p c gA0 gB0 k (aSZ p K (GsL p c gA0 gB0 k) - 2) ->
  N15 p c K gA0 gB0 k - tpF15 p c K gA0 gB0 k 0 = 5 * (LkC p c K + 6 * IZ c gA0 gB0).
Proof.
  intros Hp HK HG HF.
  destruct (kOK_more p K Hp HK) as [Ecw _].
  pose proof (cb_inv p c gA0 gB0 k) as EI. pose proof (zA_S p c gA0 gB0 k) as ES. unfold stA in ES.
  unfold N15, tpF15, nEcE, LkC. rewrite Ecw.
  set (RR := UcR (2 * p + 4) (YgL p c K gA0 gB0 k - 8 * Z.of_nat p - 30) 4).
  unfold Fb2L, FbE. rewrite Z2N.id by lia.
  unfold eEnd in HF |- *. unfold aSZ in HF |- *. unfold lifeSZ.
  assert (EG : Z.of_N (GsL p c gA0 gB0 k) = cUA c + zA p c gA0 gB0 (S k)) by (unfold GsL; lia).
  rewrite EG in *.
  set (ev := EvES p (lin3e29_chain.TsZ p K (GsL p c gA0 gB0 k) + 2)) in *.
  set (za := zA p c gA0 gB0 (S k)) in *. set (zb := zB p c gA0 gB0 k) in *. set (za0 := zA p c gA0 gB0 k) in *.
  set (aq := absQ (6 * LpN p - 4) (dtsN p)). set (cb := cellsW (blkFast (2 * p + 5) 0)).
  set (FFv := FF (2 * p + 4)). set (co := cO (4 * p + 11) 0). set (q6 := (6 * LpN p + qKv K)%N) in *.
  clearbody RR ev za zb za0 aq cb FFv co q6. clear HF EG. lia.
Qed.
