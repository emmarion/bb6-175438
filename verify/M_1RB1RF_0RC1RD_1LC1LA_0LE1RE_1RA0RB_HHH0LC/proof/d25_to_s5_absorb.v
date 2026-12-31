(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d25_window.
Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_comp lin3d18_frame lin3d25_comp lin3d25_train lin3d27_death.
Local Open Scope Z_scope.
Lemma Uout_used P : Uout P = Z.of_N (usedFN (FO P t1) (2 * LpN P - 2) (2 * LpN P - 2)).
Proof.
  unfold Uout. rewrite (UO_used P t1 (2 * Lp P - 2) (or_intror eq_refl) ltac:(lia)).
  replace (2 * LpN P - 2)%N with (N.of_nat (2 * Lp P - 2)) by (rewrite LpN_eq; lia).
  rewrite usedFN_eq. lia.
Qed.
(* All charges of a level are determined by its threshold and the first difference. *)
Lemma cA_Tthr P : cA P = 3 * Tthr P + 2.
Proof. unfold cA, delta, beta, Tthr, e. lia. Qed.
Lemma Kturn_Tthr P : Kturn P = 2 ^ muZ P - (Tthr (S P) - Tthr P).
Proof. unfold Kturn, delta, Tthr, e. lia. Qed.
(* Kturn p is 6 Lp(p) + SW(p) - SW(p+1). Summing from level 0 leaves just the final digit sum. *)
Lemma Kd_Tthr q : Kd q = 2 * Z.of_N (LpN q) + 4 - Tthr q.
Proof.
  induction q as [|p IH]; [reflexivity|]. cbn [Kd]. rewrite IH, Kturn_Tthr, !LpN_eq.
  unfold muZ. pose proof (six_Lp_power p). cbn [Lp]. lia.
Qed.
End lin3d25_window.

Module lin3d28_aend.
Import lin3t_round lin3k_phi.
Local Open Scope nat_scope.
Lemma ovfE4 P T : T = tE \/ T = t1 ->
  exists c, c <= 4 /\ roundT (enc (phiE P 0)) T = Some (enc (3 :: dg (blk P (Lp P - 1)) ++ [0]), T, c).
Proof.
  intros HT. destruct (rnd_blk P 0 (Lp_pos P)) as [e He].
  pose proof (bridge [] (blk P 0) T (Forall_nil _) HT) as HB. rewrite He in HB. cbn [app] in HB.
  exists (if e then 4 else 0). split; [destruct e; lia|]. unfold phiE. exact HB.
Qed.
End lin3d28_aend.

Module lin3m2_ahalf.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d28_aend.
Local Open Scope nat_scope.
Definition cOv (Pb : nat) : nat := match roundT (enc (phiE Pb 0)) tE with Some (_, _, c) => c | None => 0 end.
Definition WOv (Pb : nat) : list Sym := [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blk Pb (Lp Pb - 1)) ++ [0])).
Lemma cOv_spec Pb : cOv Pb <= 4 /\
  roundT (enc (phiE Pb 0)) tE = Some (enc (3 :: dg (blk Pb (Lp Pb - 1)) ++ [0]), tE, cOv Pb).
Proof. destruct (ovfE4 Pb tE (or_introl eq_refl)) as (c & Hc & HO). unfold cOv. rewrite HO. auto. Qed.
Theorem bc_ovf_x Pb rho l K n g r : rho < Lp Pb ->
  cfgR (ls l K) n (enc (phiE Pb rho)) (tc tE *> [S0]^^(usedF (FE Pb tE) rho rho + cOv Pb + g) *> r) -[tm]->+
  lin3t_round.CHr l K (repeat Tp (S (3 + (3 * rho + n)))) (WOv Pb *> [S0]^^g *> r).
Proof.
  intro Hr. destruct (cOv_spec Pb) as (Hc & HO).
  assert (HF : famOK (FE Pb tE)) by (left; reflexivity).
  pose proof (phi_jump (FE Pb tE) rho rho (cOv Pb + g) (ls l K) n r HF ltac:(cbn [maxS]; lia) (le_n rho)) as Ht.
  replace (rho - rho) with 0 in Ht by lia. cbn [phiF fst snd] in Ht.
  rewrite <- Nat.add_assoc.
  eapply evstep_progress_trans; [exact Ht|].
  rewrite (lin3b1_jump.zeros_add (cOv Pb)).
  eapply progress_trans; [exact (roundT_sound _ _ _ _ _ (ls l K) (3 * rho + n) ([S0]^^g *> r) HO)|].
  unfold WOv. rewrite Str_app_assoc, <- rs_flat.
  exact (lin3w_episodes.ovf_pp_wipe l K (3 + (3 * rho + n)) _ ([S0]^^g *> r)).
Qed.
Lemma ovf_N PE rho l K n (G g : N) r : (rho < LpN PE)%N -> (usedFN (FE PE tE) rho rho + N.of_nat (cOv PE) + g = G)%N ->
  cfgR (ls l K) n (enc (fst (phiFN (FE PE tE) rho))) (tc tE *> [S0]^^(N.to_nat G) *> r) -[tm]->+
  lin3t_round.CHr l K (repeat Tp (S (3 + (3 * N.to_nat rho + n)))) (WOv PE *> [S0]^^(N.to_nat g) *> r).
Proof.
  intros Hr <-. rewrite LpN_eq in Hr. rewrite <- (N2Nat.id rho), phiFN_eq, usedFN_eq, !N2Nat.id.
  pose proof (bc_ovf_x PE (N.to_nat rho) l K n (N.to_nat g) r ltac:(lia)) as R.
  replace (N.to_nat (N.of_nat (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho)) + N.of_nat (cOv PE) + g))
    with (usedF (FE PE tE) (N.to_nat rho) (N.to_nat rho) + cOv PE + N.to_nat g) by lia. exact R.
Qed.
End lin3m2_ahalf.

Module lin3d40_bridge.
Import lin3b2_rle.
Local Open Scope nat_scope.
Lemma den_cons1 b n L r : den ((b, n) :: L) r = [b]^^(N.to_nat n) *> den L r.
Proof. reflexivity. Qed.
End lin3d40_bridge.

Module lin3d40_hp.
Local Open Scope nat_scope.
Definition rs_rep := lin3w_episodes.rs_rep_nil.
End lin3d40_hp.

Module lin3d44_partial.
Import lin3k_phi.
Local Open Scope nat_scope.
Definition fresh (P : nat) : nat := 2 * Lp P - 2.
End lin3d44_partial.

Module lin3m1_shed.
Import lin3d18_frame.
Local Open Scope nat_scope.
Definition mS (s0 n : nat) : nat := 3 + (3 * s0 + n).
End lin3m1_shed.

Module lin3s2_train.
Import lin3k_phi lin3d18_frame lin3d25_comp lin3b2_fast.
Definition mmem (P : nat) (e : Z) : nat := Z.to_nat (2 ^ muZ P - cA P - 3 * e - 1).
Definition stepZ (U C W : Z) (e : Z) (H : N) : Z := (4 * e + (Z.of_N H - W) + C)%Z.
Definition pw2 (P : nat) : Z := Z.shiftl 1 (Z.of_nat (2 * P + 3)).
Lemma pw2_eq P : pw2 P = (2 ^ muZ P)%Z.
Proof. unfold pw2, muZ. rewrite Z.shiftl_1_l. reflexivity. Qed.
Definition memOK (P : nat) (Dg : list nat) : bool :=
  Nat.leb 1 P && list_nat_eqb Dg (lin3e1b_fastphi2.phiONW2 P (2 * lin3b1_jump.LpN P - 2)).
Lemma memOK_eq P Dg : memOK P Dg = true -> (1 <= P)%nat /\ Dg = phiO P (2 * Lp P - 2).
Proof.
  unfold memOK. intro H. apply andb_prop in H as [H1 H2]. apply Nat.leb_le in H1.
  apply list_nat_eqb_eq in H2. split; [exact H1|]. rewrite H2.
  exact (lin3e1b_fastphi2.phiONW2_top P 2).
Qed.
End lin3s2_train.

Module lin3d31_orbit.
Import lin3k_phi lin3b1_jump.
Local Open Scope nat_scope.
Lemma phiE_N P (x : N) : phiE P (N.to_nat x) = phiEN P x.
Proof. rewrite <- phiEN_eq, N2Nat.id. reflexivity. Qed.
Lemma phiO_N P (x : N) : phiO P (N.to_nat x) = phiON P x.
Proof. rewrite <- phiON_eq, N2Nat.id. reflexivity. Qed.
End lin3d31_orbit.

Module lin3m2_reent.
Import lin3t_round lin3k_phi lin3b1_jump lin3d14_kappa lin3d16_comp lin3d18_frame lin3d25_comp lin3d28_climb lin3d44_partial.
Local Open Scope nat_scope.
Definition mReZ (P : nat) (e : Z) (H0 : nat) : Z :=
  (Z.of_nat (rl (enc (phiO P (fresh P)))) + (Uout P + e) + 12 + Z.of_nat (tlen t1) +
   (- 4 * e + beta P - 4) - 3 * cstep P e H0 + Fc (S P))%Z.
Definition mRe (P : nat) (e : Z) (H0 : nat) : nat := Z.to_nat (mReZ P e H0).
End lin3m2_reent.

Module lin3m3_reent.
Import lin3d25_comp lin3d16_comp lin3d28_climb lin3s2_train.
(* The gaps G, H0, H1 take a fresh register of width P up one width by a
   marker and a completion; e is its offset and st the one it leaves. *)
Definition Reent (P : nat) (G H0 H1 : N) (e st : Z) : Prop :=
  let e1 := cstep P e (N.to_nat H0) in
  e = (Z.of_N G - Uout P)%Z /\ Z.even e = true /\ (20 * Z.of_nat (S P) + 10 <= Z.of_N H0)%Z /\
  (e1 <= - Tthr (S P) - Z.of_nat (S P) - 4)%Z /\ Z.even e1 = true /\
  st = stepZ (Uout (S P)) (lin3d25_comp.cA (S P)) (pw2 (S P)) e1 H1 /\ (0 <= st + Uout (S P))%Z.
End lin3m3_reent.

Module lin3m3_child.
Import lin3k_phi lin3b1_jump lin3c2_phi List ListNotations.
Definition entryWord (P : nat) := enc (dg (lin3e1b_fastphi2.blkW2 P (lin3b1_jump.LpN P - 1)) ++ [0%nat]).
Lemma entryWord_eq P : entryWord P = Vpl P.
Proof.
  unfold entryWord, Vpl, WP. rewrite lin3e1b_fastphi2.blkW2_eq.
  pose proof (Lp_pos P). replace (LpN P - 1)%N with (N.of_nat (Lp P - 1)) by (rewrite LpN_eq; lia).
  rewrite blkN_eq. reflexivity.
Qed.
End lin3m3_child.


Module lin3s5_child.
Import lin3t_round lin3k_phi lin3b1_jump lin3b2_fast List ListNotations.
Fixpoint cellsD (D : list nat) : nat := match D with [] => 0 | d :: D' => d + 3 + cellsD D' end.
Lemma cellsD_eq D : cellsD D = cellsP (D, tE).
Proof.
  unfold cellsP. cbn [tlen tc length fst]. rewrite Nat.add_0_r.
  induction D as [|d D IH]; [reflexivity|]. cbn [cellsD enc]. rewrite rl_app, <- IH.
  destruct d as [|d]; cbn [dt]; [reflexivity|]. rewrite rl_app, rl_rep. cbn [rl rtl]. lia.
Qed.
End lin3s5_child.

Module lin3s7_cells.
Import lin3t_round lin3k_phi lin3b1_jump lin3s7_blk.
Local Open Scope N_scope.
Definition sOf (xm : bool) (LP rho : N) : N := if xm then rho + 1 else rho + LP + 1.
Definition xd (xm : bool) : nat := if xm then 1%nat else 0%nat.
Lemma phiON_sOf P xm rho : rho < LpN P ->
  phiON P (sOf xm (LpN P) rho) = (2 :: xd xm :: dg (blkN P rho) ++ [0])%nat.
Proof.
  intro H. pose proof (LpN_pos P). unfold phiON, phiVO_hwN, oddhw, sOf, xd.
  destruct xm.
  - destruct (N.eqb_spec (rho + 1) 0); [lia|]. destruct (N.leb_spec (rho + 1) (LpN P)); [|lia].
    replace (rho + 1 - 1) with rho by lia. reflexivity.
  - destruct (N.eqb_spec (rho + LpN P + 1) 0); [lia|].
    destruct (N.leb_spec (rho + LpN P + 1) (LpN P)); [lia|].
    replace (rho + LpN P + 1 - LpN P - 1) with rho by lia. reflexivity.
Qed.
Lemma cellsD_app A B : lin3s5_child.cellsD (A ++ B) = (lin3s5_child.cellsD A + lin3s5_child.cellsD B)%nat.
Proof. induction A as [|d A IH]; cbn [app lin3s5_child.cellsD]; lia. Qed.
Lemma cellsD_dg w : N.of_nat (lin3s5_child.cellsD (dg w)) = 6 * N.of_nat (length w) + cellsW w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [dg length cellsW]. rewrite cellsD_app, Nat2N.inj_add, IH.
  rewrite Nat2N.inj_succ. destruct x; cbn [pdig lin3s5_child.cellsD ccl]; lia.
Qed.
Definition vOf (F : fam) (xm : bool) (LP rho : N) : N :=
  match F with FO _ _ => sOf xm LP rho | _ => rho end.
Definition preD (F : fam) (xm : bool) : list nat := match F with FO _ _ => [2; xd xm]%nat | _ => [2%nat] end.
Lemma vOf_max F P T xm rho : F = FO P T \/ F = FE P T -> rho < LpN P ->
  vOf F xm (LpN P) rho <= maxSN F.
Proof. intros [-> | ->] H; cbn [vOf maxSN]; [unfold sOf; destruct xm|]; lia. Qed.
Lemma block_digits F P T xm rho : F = FO P T \/ F = FE P T -> rho < LpN P ->
  phiFN F (vOf F xm (LpN P) rho) = (preD F xm ++ dg (blkN P rho) ++ [0%nat], T).
Proof.
  intros [-> | ->] Hr; cbn [phiFN vOf preD].
  - rewrite phiON_sOf by exact Hr. reflexivity.
  - reflexivity.
Qed.
Lemma rl_enc_cellsD D : rl (enc D) = lin3s5_child.cellsD D.
Proof. rewrite lin3s5_child.cellsD_eq. unfold lin3b2_fast.cellsP. cbn [tlen tc length fst snd]. lia. Qed.
Lemma block_cells F P T xm rho : F = FO P T \/ F = FE P T -> rho < LpN P ->
  N.of_nat (cellsFN F (vOf F xm (LpN P) rho)) =
  N.of_nat (lin3s5_child.cellsD (preD F xm)) + 6 * N.of_nat P + 3 + N.of_nat (tlen T) + cellsW (blkN P rho).
Proof.
  intros HF Hr. unfold cellsFN. rewrite (block_digits _ _ _ _ _ HF Hr). cbn [fst snd].
  rewrite rl_enc_cellsD, !cellsD_app, !Nat2N.inj_add, cellsD_dg, blkN_length.
  cbn [lin3s5_child.cellsD]. lia.
Qed.
Lemma cellsW_sD w : cellsW w + 2 * N.of_nat (length w) = sD w + 4 * nfrz w.
Proof.
  induction w as [|x w IH]; [reflexivity|]. cbn [cellsW sD nfrz length]. rewrite Nat2N.inj_succ.
  destruct x; cbn [ccl dlt nfz]; lia.
Qed.
End lin3s7_cells.
