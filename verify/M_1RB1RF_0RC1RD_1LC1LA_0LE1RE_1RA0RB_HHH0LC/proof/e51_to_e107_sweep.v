(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e93_sweep.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand e17_to_e54_endl e54_to_e90_res r_to_t_count c3_to_d16_seeds.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e51_vb.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d25_train lin3e51_blife lin3e51_wake lin3e90_dig.
Local Open Scope nat_scope.
(* The same at the second index: a register on the side t1 opens the word one pair further on, and there it is a word
   one level below. It has spent the first round already, and the rest is the death of a fresh register. *)
Theorem second_life v T p Y U g : T = tE \/ T = t1 -> 1 <= p -> (v = true -> 2 <= p) ->
  encF (ladder v T p) (entry p) = (Tp :: T1 :: Y, U) -> forall D K l n r, sweepE [3] (enc D) = End (stkL (0 :: K)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (tc U *> [S0]^^(Bgap p + g) *> r)) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K)) ([S0]^^(6 * Lp p - 3) *> train (endW v T) p g r).
Proof.
  intros HT Hp Hv E D K l n r HS. apply (touch_walk _ _ _ _ _ _ HS). rewrite stkL_stk.
  change (rev (0 :: K)) with (rev K ++ [0]). change (stk (1 :: rev K ++ [0])) with (stk ((1 :: rev K) ++ [0])). rewrite stk_snoc.
  destruct p as [|q]; [lia|]. assert (Hq : v = true -> 1 <= q) by (intro V; specialize (Hv V); lia).
  assert (H1 : v = true -> 1 <= S q) by lia. pose proof (Lp_pos q) as L. set (F := ladder v T (S q)) in *.
  assert (OK : famOK F /\ maxS F = 2 * Lp (S q)).
  { unfold F, ladder. destruct v; split; first [exact HT|exact (H1 eq_refl)|reflexivity]. }
  destruct (phiF_step F (proj1 OK) (entry (S q)) ltac:(rewrite (proj2 OK); unfold entry; cbn [Lp]; lia)) as [c Hc].
  rewrite E in Hc. cbn [fst snd] in Hc. set (s := entry (S q) - 1) in *.
  pose proof (roundT_cells _ _ _ _ _ Hc) as C. pose proof (Bgap_cells v T (S q) H1) as B1. pose proof (Bgap_cells v T q Hq) as B0.
  fold F in B1. unfold cellsF in B1. rewrite E in B1. cbn [fst snd] in B1. fold (cellsF F s) in C.
  assert (Le : c <= Bgap (S q)).
  { pose proof (ladder_cells v T (S q) s H1) as X. fold F in X. pose proof (clO_le (S q) s). pose proof (lin3d18_late.Lp_ge (S q)).
    unfold closing, cellsF in *. destruct v; lia. }
  eapply evstep_trans; [apply lin3e58_hand.base2|]. replace (Bgap (S q) + g) with (c + (Bgap (S q) - c + g)) by lia. rewrite zeros_add.
  eapply evstep_trans; [exact (after_gadget (base (ls (base l (3 + n)) (stk (1 :: rev K))) 2) Y U _ _ c _ Hc)|].
  pose proof (drop_level v T q s 2 (Bgap (S q) - c + g) (Bgap q + g) (ls (base l (3 + n)) (stk (1 :: rev K))) r HT Hq
    ltac:(unfold s, entry; lia) ltac:(fold F; unfold cellsF in *; unfold s, entry in *; cbn [Lp] in *; lia)) as R.
  unfold on_level in R at 1. fold F in R. destruct (encF F s) as [X V].
  eapply evstep_trans; [exact R|]. eapply evstep_trans; [exact (progress_evstep _ _ _ (dies v T q HT Hq _ g r))|].
  unfold CHr at 1. rewrite <- lin3w_wipe.ls_append. replace (6 + 3 * s + 2) with (6 * Lp (S q) - 1) by (unfold s, entry; cbn [Lp]; lia).
  pose proof (short_pair _ _ _ _ q (result_dies v T q ([S0]^^g *> r) Hq)) as Z.
  exact (result_digits _ _ _ _ (base l (3 + n)) (1 :: rev K) Z ltac:(discriminate)).
Qed.
End lin3e51_vb.

Module lin3e107_frzv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c3_marker lin3e17_any lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_mark lin3e93_hd0.
Local Open Scope nat_scope.
Lemma dn_vA l K1c : AK (0 :: l :: K1c) -> (6 <= fst (st (0%nat :: l :: K1c)))%Z ->
  Inv ((rev K1c ++ [l + 2]) ++ [0; 0]) /\
  fin ((rev K1c ++ [l + 2]) ++ [0; 0]) = (2 * snd (st (0%nat :: l :: K1c)) + 8, 2 * fst (st (0%nat :: l :: K1c)) - 7)%Z.
Proof. intros HA H1. pose proof (hf_spec (l + 2)). dig K1c K1c [l + 2; 0; 0]. Qed.
Lemma dn_vB K2c : AK (0 :: 0 :: K2c) -> (6 <= fst (st (0%nat :: 0%nat :: K2c)))%Z ->
  Inv (rev K2c ++ [2]) /\
  (2 * fst (fin (rev K2c ++ [2%nat])) = snd (st (0%nat :: 0%nat :: K2c)) + 3 /\
   2 * snd (fin (rev K2c ++ [2%nat])) = fst (st (0%nat :: 0%nat :: K2c)) - 4)%Z.
Proof. intros HA H1. dig K2c K2c [2]. Qed.
Lemma dn_vC K3 : AK (0 :: K3) -> Inv (rev K3) /\ (2 * fs (rev K3) = snd (st (0%nat :: K3)) - 1)%Z.
Proof.
  cbn [AK st]. intros (_ & HA). destruct (J_unzip K3 [] (conj HA I)) as [I1 I2]. rewrite app_nil_r in I1, I2. split; [exact I1|].
  unfold fs. rewrite I2. cbn [stD]. unfold step. cbn [snd]. lia.
Qed.
Definition fzV (Y : list rt) (r : side) : side := [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r.
(* a V register, one blank and a frozen word that wakes: any first blank N - 3, any far part Far and wake result Beh (WT: the wake); the laws for the single words are instances *)
Section CellV.
Variables (N : nat) (Y : list rt).
Variables Far Beh : side -> side.
Hypothesis WT : forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(N - 3) *> Beh r).
Lemma frzV_coreN q B0 lo : lo <= 2 -> Inv (B0 ++ [lo; 0]) -> ds (B0 ++ [lo; 0]) <= 3 * q + 1 -> length B0 <= 2 * q ->
  (6 <= fst (fin (B0 ++ [lo; 0%nat])))%Z -> (0 <= snd (fin (B0 ++ [lo; 0%nat])))%Z ->
  Vstep (fun (_ : unit) r => [S0]^^1 *> fzV Y (Far r)) (fun _ => Beh) (fun _ => N - 3) tE 1 (passes q) B0 lo.
Proof.
  intros Hlo HS1 HS2 LB HS3 HS4.
  destruct (preV_core [] B0 lo 1 ltac:(constructor) Hlo ltac:(lia) HS1)
    as (j & l & K1c & B' & lo' & [Hl _] & B1 & B2 & B3 & B4 & EM & R1).
  rewrite <- B2 in HS3, HS4.
  destruct (dn_vA l K1c B1 HS3) as (I1 & I2).
  destruct (preV_core [] (rev K1c ++ [l + 2]) 0 1 ltac:(constructor) ltac:(lia) ltac:(lia) I1) as (j2 & l2 & K2c & B2' & lo2' & Hl2 & C1 & C2 & C3 & C4 & EM2 & R2).
  assert (l2 = 0) by lia. subst l2. cbn [app vdg vT vc Nat.add] in EM2, R2.
  assert (LK2 : length K2c = length K1c + 1) by (rewrite C3, length_app, length_rev; cbn [length]; lia).
  assert (C5 : (6 <= fst (st (0%nat :: 0%nat :: K2c)))%Z) by (rewrite C2, I2; cbn [fst]; clear - HS4; lia).
  destruct (dn_vB K2c C1 C5) as (J1 & J2 & J2').
  destruct (preP_core [] (rev K2c) 2 t1 ltac:(constructor) eq_refl J1) as (j3 & K3 & D3 & E1 & E2 & E3 & E4 & E5 & R3).
  cbn [app rev] in E5, R3. rewrite app_nil_r in E5.
  destruct (dn_vC K3 E1) as (F1 & F2).
  exists (j3 + 1 + (1 + j2) + (1 + j)), (rev K3).
  split; [exact F1|].
  split; [rewrite F2, E2, <- B2; rewrite C2, I2 in J2'; cbn [snd fst] in J2'; lia|].
  split; [rewrite length_rev, E3, length_rev; lia|].
  split; [count|].
  intros _ l0 n r. cbn [app] in R1, EM.
  eapply evstep_trans; [apply R1|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j + n) ([S1] *> rs (T1 :: T0 :: T1 :: Y) (Far r)) EM) as RC.
  eapply evstep_trans; [apply progress_evstep; exact RC|].
  eapply evstep_trans; [apply R2|].
  pose proof (mcontact_sound _ _ _ _ _ _ l0 (3 * j2 + (3 + (3 * j + n))) (rs (T1 :: Y) (Far r)) EM2) as RC2.
  eapply evstep_trans; [apply progress_evstep; exact RC2|].
  eapply evstep_trans; [apply R3|].
  eapply evstep_trans; [apply progress_evstep; exact (WT D3 K3 l0 _ r E5)|].
  replace (3 * (j3 + 1 + (1 + j2) + (1 + j)) + n) with (3 + (3 * j3 + (3 + (3 * j2 + (3 + (3 * j + n)))))) by (clear;lia).
  apply evstep_refl.
Qed.
Theorem frozen_V_laws : VLaws (fun r => [S0]^^1 *> fzV Y (Far r)) Beh (N - 3) 12 1.
Proof. apply V_laws; [lia|]. intros. apply frzV_coreN; lia || assumption. Qed.
End CellV.
End lin3e107_frzv.
