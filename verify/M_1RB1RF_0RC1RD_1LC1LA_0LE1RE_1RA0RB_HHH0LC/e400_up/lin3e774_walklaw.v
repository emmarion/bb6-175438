From BusyCoq Require BB62 Individual62.
From L3 Require lin3b1_jump lin3b2_rle lin3d40_bridge lin3e103_asc lin3e17_ret lin3e20_asc lin3e20_zone lin3e774_merge lin3e9_inv lin3k_phi lin3m2_ahalf lin3r_round lin3t_round lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e9_inv lin3e17_ret lin3e20_asc lin3e20_zone.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e103_asc.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e570_row.rowIn.
From L3 Require Import lin3e774_merge.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma train_WR P s n G Gs g Bs s1 n1 Ge PE rhoE nE Rt :
  1<=P -> Crosses P s n G Gs Bs s1 n1 Ge -> merges P s1 n1 Ge rhoE nE ->
  PEof P=PE -> (4100<=g)%N ->
  (usedFN (FE PE tE) rhoE rhoE + N.of_nat (cOv PE) <= g - 4)%N ->
  AscWR P s n G [(Gs, Some g, None)] Rt (fst (newGs Bs (5 + 3 * rhoE + nE)%N))
       [(snd (newGs Bs (5 + 3 * rhoE + nE)%N), None,
         Some (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N)] Rt.
Proof.
 intros HP (HB & _ & Run) [Hr E] Eq Hg Room l0 _.
 set (g' := (g - 4 - usedFN (FE PE tE) rhoE rhoE - N.of_nat (cOv PE))%N).
 exists Bs,(5+3*rhoE+nE)%N,(sRuns (WOv PE) ++ (S0,g')::Rt).
 split.
 - unfold Arr,denZ. cbn [runsZ btoks ls flat_map runsB]. rewrite trailRuns_den,denA_some by exact HP.
   eapply evstep_progress_trans;[apply Run|].
   pose proof (E g (ls l0 (btoks Bs)) (den Rt 0inf) Hg) as R1.
   rewrite Eq in R1,Hr.
    pose proof (phiFN_eq (FE PE tE) (N.to_nat rhoE)) as EF. rewrite N2Nat.id in EF. rewrite EF in R1. cbn [phiF fst] in R1.
    pose proof (usedFN_eq (FE PE tE) (N.to_nat rhoE) (N.to_nat rhoE)) as EU. rewrite N2Nat.id in EU.
    assert (Hr' : N.to_nat rhoE < Lp PE) by (rewrite LpN_eq in Hr; lia).
    pose proof (bc_ovf_x PE (N.to_nat rhoE) l0 (btoks Bs) (N.to_nat nE) (N.to_nat g') (den Rt 0inf) Hr') as R2.
    replace (usedF (FE PE tE) (N.to_nat rhoE) (N.to_nat rhoE) + cOv PE + N.to_nat g') with (N.to_nat (g - 4)) in R2
      by (unfold g'; lia).
    eapply progress_trans; [exact R1|]. eapply progress_evstep_trans; [exact R2|].
    unfold Walk, lin3w_wipe.CHr.
    rewrite sRuns_den, lin3d40_bridge.den_cons1.
    rewrite <- (app_nil_r (repeat Tp _)), rs_repP. cbn [rs].
    replace (N.to_nat (5 + 3 * rhoE + nE)) with (S (S (3 + (3 * N.to_nat rhoE + N.to_nat nE)))) by lia.
    apply evstep_refl.
 - split;[exact HB|]. split;[lia|].
   rewrite gapsR_new,denZ_cons. unfold runsA,runsB. rewrite Eq. reflexivity.
Qed.
