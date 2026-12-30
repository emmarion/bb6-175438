(* Fast word and cell counts for a register. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List PArith NArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Export b2_to_d1_level2.
From L3 Require Import b2_to_s3_walk e0_to_e0_fastphi r_to_t_count.
From L3 Require lin3z09_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3z09_blkw.
Import lin3s7_blk lin3z09_word.
Local Open Scope N_scope.
Definition cellY (P : nat) (rho : N) : N :=
  readWord (fun _ low e => e + cellsW low) P rho.
Theorem cellY_eq P rho : cellY P rho = cellsW (lin3b1_jump.blkN P rho).
Proof.
  unfold cellY. apply (readWord_ok _ cellsW). intros w b. symmetry. apply cellsW_app.
Qed.
Definition cellO (P : nat) (s : N) : N :=
  if s =? 0 then 13 + 6 * ofn P + cellY P (lin3e0_fastphi.LpF P - 1)
  else let L := lin3e0_fastphi.LpF P in
    if s <=? L then 12 + 6 * ofn P + cellY P (s - 1) else 11 + 6 * ofn P + cellY P (s - L - 1).
End lin3z09_blkw.
