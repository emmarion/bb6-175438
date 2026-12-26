From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_death lin3e77_rold lin3m2_ahalf lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d26_debris lin3d27_death lin3e13_turn lin3e23_body lin3e23_seq lin3e25_body lin3e65_lock lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e74_cyc lin3e76_gap lin3e76_res lin3e36_res lin3e29_chain lin3e16_res lin3e71_step lin3e22_stop lin3e78_old.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
#[local] Set Default Proof Using "All".
Section Real.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation P0 := (P0K (m0 + 2)).
Variables (jw j0 : nat) (Fb0 : N) (R0 R : side) (G : nat).
Hypothesis HW : winsB p (m0 + 5) jw (m0 + 2) j0 = true.
Hypothesis HF : Fin R0.
Hypothesis HG : Good m0 l 0 Fb0.
Hypothesis HO : OldOK ka.
Hypothesis Hg0 : gapZ p c K ka gA gB Fb0 0 = (4 + Z.of_N (GK ka 0))%Z.
Hypothesis HR0 : R0 = lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(4 + G) *> R.
Hypothesis Hroom : (lin3d27_death.Kd P0 <= Z.of_nat G - lin3d25_comp.Uout P0)%Z.
Lemma SP0 : S P0 = (2 * p + 4)%nat.
Proof. pose proof HR as (_ & HN & HL & _). rewrite (P0K_real m0 l Hm HN HL). lia. Qed.
Lemma WOv_mem X : lin3m2_ahalf.WOv (2 * p + 4) *> X = D7 (Vpl (S P0)) X.
Proof. rewrite SP0, lin3e13_turn.WOv_D7. reflexivity. Qed.
Lemma oldM_memR X : forall j,
  [S0]^^(N.to_nat (GK ka j)) *> lin3e77_rold.oldM ka p (4 + N.to_nat (GK ka 0)) X j =
  memR P0 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq 1 j))) ([S0]^^(N.to_nat (GK ka 0)) *> X).
Proof.
  induction j as [|j IH]; [reflexivity|].
  rewrite seq_S, rev_app_distr. change (1 + j) with (S j). cbn [rev app map memR lin3e77_rold.oldM].
  rewrite WOv_mem. do 2 f_equal.
  replace (match j with O => 4 + N.to_nat (GK ka 0) | S _ => 4 + N.to_nat (GK ka j) end) with (4 + N.to_nat (GK ka j)) by (destruct j; reflexivity).
  rewrite zeros_add. f_equal. exact IH.
Qed.
Lemma Rold_memR : (1 <= i0K ka)%nat ->
  [S0]^^(N.to_nat (GK ka (i0K ka - 1))) *>
    lin3e77_rold.oldM ka p (Z.to_nat (gapZ p c K ka gA gB Fb0 0)) R0 (i0K ka - 1) =
  memR P0 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq 0 (i0K ka)))) ([S0]^^G *> R).
Proof.
  intro Hi. rewrite Hg0. replace (Z.to_nat (4 + Z.of_N (GK ka 0))) with (4 + N.to_nat (GK ka 0)) by lia.
  rewrite oldM_memR. replace (i0K ka) with (S (i0K ka - 1)) at 2 by lia.
  cbn [seq]. cbn [rev]. rewrite map_app, memR_app. cbn [map memR]. rewrite HR0, WOv_mem, zeros_add. reflexivity.
Qed.
Lemma i0_ge : (2 <= i0K ka)%nat.
Proof. unfold i0K. lia. Qed.
Theorem death_odd : Nat.odd m0 = true ->
  exists g', Z.of_nat g' = (Z.of_nat G - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0)%Z /\
  SA p (map N.to_nat (lTkA l)) (Z.to_nat gA) (Z.to_nat gB) 0 Fb0 R0 -[tm]->+
  lin3w_wipe.CHr (resN (LOd m0 l Fb0) (map (chk ka) (seq 0 k))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R).
Proof.
  intro Ho. pose proof HR as (_ & HN & HL & _).
  destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _ & IK).
  assert (HP : (1 <= P0)%nat) by (unfold P0K; lia).
  destruct (lin3d31_death.death_casc_E P0 HP (resN (LOd m0 l Fb0) (map (chk ka) (seq 0 k))) 2 G R Hroom) as (g' & Eg & Hd).
  exists g'. split; [exact Eg|].
  eapply progress_trans; [|exact Hd].
  eapply progress_evstep_trans; [exact (odd_res_real m0 l Hm Ho HR jw j0 Fb0 R0 HW HF HG)|].
  rewrite (lin3e77_rold.RoldO_struct m0 l Hm HR jw j0 Fb0 R0 HW HG Ho), (Rold_memR ltac:(pose proof i0_ge; lia)).
  eapply evstep_trans; [exact (old_loop ka ltac:(lia) HO _ _)|].
  rewrite (chunks_join ka _ _ ltac:(lia)).
  replace (i0K ka + S (k - i0K ka - 1)) with k by lia. apply evstep_refl.
Qed.
Theorem death_even : (2 <= m0)%nat -> Nat.even m0 = true -> forall Fbs,
  Fbs = FbQ p c K ka gA gB 0 Fb0 k ->
  exists g', Z.of_nat g' = (Z.of_nat G - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0)%Z /\
  SA p (map N.to_nat (lTkA l)) (Z.to_nat gA) (Z.to_nat gB) 0 Fb0 R0 -[tm]->+
  lin3w_wipe.CHr (resN (LE l Fbs) (map (chk ka) (seq 0 (S k)))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R).
Proof.
  intros H2 He Fbs EF. pose proof HR as (_ & HN & HL & _).
  destruct (fits_even m0 l H2 He HN HL) as (FT & _ & IK & _).
  assert (HP : (1 <= P0)%nat) by (unfold P0K; lia).
  destruct (lin3d31_death.death_casc_E P0 HP (resN (LE l Fbs) (map (chk ka) (seq 0 (S k)))) 2 G R Hroom) as (g' & Eg & Hd).
  exists g'. split; [exact Eg|].
  eapply progress_trans; [|exact Hd].
  eapply progress_evstep_trans; [exact (even_res_real m0 l H2 He HR jw j0 Fb0 R0 HW HF HG)|].
  rewrite (lin3e77_rold.RoldE_struct m0 l Hm HR jw j0 Fb0 R0 HW HG H2 He), (Rold_memR ltac:(pose proof i0_ge; lia)).
  eapply evstep_trans; [exact (old_loop ka ltac:(lia) HO _ _)|].
  rewrite (chunks_join ka _ _ ltac:(lia)). rewrite <- EF.
  replace (i0K ka + S (k - i0K ka)) with (S k) by lia. apply evstep_refl.
Qed.
End Real.
#[local] Unset Default Proof Using.
