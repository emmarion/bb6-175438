(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e9_to_e16_pi r_to_t_count.
From L3 Require lin3c1_entry lin3e16_child lin3e17_word.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e19_head.
Import lin3k_phi.
Local Open Scope nat_scope.
Lemma stk_ge2 D : Forall (le 2) (stk D).
Proof. unfold stk. apply Forall_rev. apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (y & <- & _). lia. Qed.
Local Open Scope N_scope.
Local Close Scope N_scope.
End lin3e19_head.

Module lin3e19_land.
Import lin3b1_jump lin3r13_psi lin3r19_jump lin3e15_psi.
Theorem land F s s' U : famOK F -> s <= maxSN F -> s' <= maxSN F -> 1 <= U ->
  (psi F s' = psi F s - Z.of_N U)%Z -> s' <= s /\ usedFN F s (s - s') = U.
Proof.
  intros HF Hs Hs' HU E.
  assert (H : s' <= s).
  { destruct (N.le_gt_cases s' s) as [H|H]; [exact H|exfalso].
    pose proof (psi_mono F s' (s' - s) HF Hs' ltac:(lia)) as M.
    replace (s' - (s' - s)) with s in M by lia. lia. }
  pose proof (used_psi F s (s - s') HF Hs ltac:(lia)) as U1. replace (s - (s - s')) with s' in U1 by lia. lia.
Qed.
End lin3e19_land.

Module lin3e29_pass.
Import lin3t_round lin3b1_jump lin3r13_psi lin3s7_blk lin3r20_round lin3e15_psi.
Local Open Scope nat_scope.
Local Open Scope N_scope.
Theorem psiE_G Pe wE : okG wE -> length wE = Pe ->
  psi (FE Pe tE) (idx wE) = (Ew wE - (4 * Z.of_nat Pe + 8))%Z.
Proof.
  intros Hok Hl. destruct (okG_blk wE Hok) as (_ & Hlt & Hb). rewrite Hl in Hlt, Hb.
  assert (HF : famOK (FE Pe tE)) by (left; reflexivity).
  rewrite (psi_fam_G (FE Pe tE) (idx wE) HF) by (cbn [maxSN rrF isOdd levF]; lia).
  unfold offF. cbn [rrF hdF isOdd levF baseF tlen tc length]. rewrite Hb. lia.
Qed.
End lin3e29_pass.
