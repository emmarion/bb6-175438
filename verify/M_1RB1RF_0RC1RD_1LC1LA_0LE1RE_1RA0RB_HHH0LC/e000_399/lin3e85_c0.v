From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_death lin3m2_ahalf lin3w_wipe.
From L3 Require Import lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d26_debris lin3d27_death lin3e13_turn lin3e21_chk lin3e65_lock lin3e35_kap lin3e36_deb lin3e63_step lin3e74_cyc lin3e76_gap lin3e76_res lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e21_res.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e22_stop lin3e23_body lin3e23_seq lin3e25_body lin3e56_memo.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e78_old lin3e78_word lin3e77_rold lin3e71_step lin3e16_res.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section C0.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Hypothesis HNA2 : lNA l <= WB (lp l) - 2.
Hypothesis HSB : Z.of_N (lgSB l) <= 16 ^ Z.of_nat (lp l).
Variables (jw0 j0 : nat).
Hypothesis HW : winsB (lp l) (m0 + 5) jw0 (m0 + 2) j0 = true.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Definition hB0 : Z := WA p - cCA c - 3 * zA p c gA gB 0.
Definition c0N2 (n0 : N) : option N :=
  let m := Z.of_N n0 - 1 in
  let y := m - (hB0 - gB) - cUB c in
  if (1 <=? hB0) && (Z.of_N (lgSB l) <=? m) && (hB0 <=? m) && (gB <=? hB0) && (cKd c <=? y) && (lNA l <=? gdZ p) then Some (Z.to_N (y - cKd c)) else None.
End C0.
Local Open Scope nat_scope.
Lemma oldM_SS ka p g0 R0 j :
  lin3e77_rold.oldM ka p g0 R0 (S (S j)) =
  lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(4 + N.to_nat (GK ka (S j))) *> lin3e77_rold.oldM ka p g0 R0 (S j).
Proof. reflexivity. Qed.
Lemma old_loop1 ka j : (3 <= ka)%nat -> OldOK ka -> (j <= i0K ka - 1)%nat -> forall l0 R,
  cfgR l0 2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2)))
       (memR (P0K ka) 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq 1 j))) R) -[tm]->*
  cfgR (resN l0 (map (chk ka) (seq 1 j))) 2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2))) R.
Proof.
  intros Hk HO Hj l0 R.
  assert (HP : (1 <= P0K ka)%nat) by (unfold P0K; lia).
  pose proof (deb_dsweep (P0K ka) (debB_K ka Hk)) as Hd. rewrite (debc_K ka Hk) in Hd.
  pose proof (e16_loop (P0K ka) 4 HP Hd (map (fun i => (N.to_nat (GK ka i), chk ka i)) (rev (seq 1 j))) l0 R) as X.
  rewrite !map_map in X. cbn [fst snd] in X. rewrite <- map_rev, rev_involutive in X. apply X.
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (i & <- & Hi). apply in_rev, in_seq in Hi.
  cbn [fst snd chk]. destruct (HO i ltac:(lia)) as [Nw HN].
  exact (old_pass ka i Nw Hk ltac:(lia) HN).
Qed.
Lemma chunks_join1 ka nn l0 : (3 <= ka)%nat -> (2 <= i0K ka)%nat ->
  resN (resN l0 (map (fun k => (nk (P0K ka) (dK ka) (G0K ka) k, Wk (P0K ka) (dK ka) (G0K ka) k)) (seq 0 (S nn)))) (map (chk ka) (seq 1 (i0K ka - 1)))
  = resN l0 (map (chk ka) (seq 1 (i0K ka - 1 + S nn))).
Proof.
  intros Hk Hi. rewrite <- resN_app, seq_app, map_app. replace (1 + (i0K ka - 1)) with (i0K ka) by lia.
  rewrite (map_seq_shift (chk ka) (S nn) (i0K ka)).
  do 2 f_equal. apply map_ext. intro k. apply chk_shift. exact Hk.
Qed.
Section Irr.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Variables (jw0 j0 : nat).
Hypothesis HW : winsB (lp l) (m0 + 5) jw0 (m0 + 2) j0 = true.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation P0 := (P0K (m0 + 2)).
Lemma SP0x : S P0 = (2 * p + 4)%nat.
Proof using Hm HR. pose proof HR as (_ & HN & HL & _). rewrite (P0K_real m0 l Hm HN HL). lia. Qed.
Lemma WOv_memx X : lin3m2_ahalf.WOv (2 * p + 4) *> X = D7 (Vpl (S P0)) X.
Proof using Hm HR. rewrite SP0x, lin3e13_turn.WOv_D7. reflexivity. Qed.
Lemma oldM_memR1 X G : forall j,
  [S0]^^(N.to_nat (GK ka (S j))) *> lin3e77_rold.oldM ka p (4 + G) X (S j) =
  memR P0 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq 1 (S j)))) ([S0]^^G *> X).
Proof using Hm HR.
  induction j as [|j IH].
  - cbn [seq rev app map memR lin3e77_rold.oldM]. rewrite WOv_memx. reflexivity.
  - rewrite oldM_SS, WOv_memx, seq_S, rev_app_distr. change (1 + S j) with (S (S j)). cbn [rev app map memR].
    rewrite (zeros_add 4 (N.to_nat (GK ka (S j)))), IH. reflexivity.
Qed.
Theorem death_irr_odd Fb0 R0 G : lin3e25_body.Fin R0 -> Good m0 l 0 Fb0 ->
  Z.to_nat (gapZ p c K ka gA gB Fb0 0) = 4 + G ->
  (lin3d27_death.Kd P0 <= Z.of_nat G - lin3d25_comp.Uout P0)%Z -> Nat.odd m0 = true ->
  exists g', Z.of_nat g' = (Z.of_nat G - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0)%Z /\
  SA p (map N.to_nat (lTkA l)) (Z.to_nat gA) (Z.to_nat gB) 0 Fb0 R0 -[tm]->+
  lin3w_wipe.CHr (resN (LOd m0 l Fb0) (map (chk ka) (seq 1 (k - 1)))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R0).
Proof using Hm HR HW.
  intros HF HG Hg0 Hroom Ho. pose proof (OldOK_all ka ltac:(lia)) as HO. pose proof HR as (_ & HN & HL & _).
  destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _ & IK).
  assert (HP : (1 <= P0)%nat) by (unfold P0K; lia).
  assert (Hi : (2 <= i0K ka)%nat) by (unfold i0K; lia).
  destruct (lin3d31_death.death_casc_E P0 HP (resN (LOd m0 l Fb0) (map (chk ka) (seq 1 (k - 1)))) 2 G R0 Hroom) as (g' & Eg & Hd).
  exists g'. split; [exact Eg|].
  eapply progress_trans; [|exact Hd].
  eapply progress_evstep_trans; [exact (odd_res_real m0 l Hm Ho HR jw0 j0 Fb0 R0 HW HF HG)|].
  rewrite (lin3e77_rold.RoldO_struct m0 l Hm HR jw0 j0 Fb0 R0 HW HG Ho), Hg0.
  replace (i0K ka - 1) with (S (i0K ka - 2)) by lia. rewrite oldM_memR1.
  eapply evstep_trans; [exact (old_loop1 ka (S (i0K ka - 2)) ltac:(lia) HO ltac:(lia) _ _)|].
  replace (S (i0K ka - 2)) with (i0K ka - 1) by lia. rewrite (chunks_join1 ka _ _ ltac:(lia) Hi).
  replace (i0K ka - 1 + S (k - i0K ka - 1)) with (k - 1) by lia. apply evstep_refl.
Qed.
Theorem death_irr_even Fb0 R0 G : lin3e25_body.Fin R0 -> Good m0 l 0 Fb0 ->
  Z.to_nat (gapZ p c K ka gA gB Fb0 0) = 4 + G ->
  (lin3d27_death.Kd P0 <= Z.of_nat G - lin3d25_comp.Uout P0)%Z -> (2 <= m0)%nat -> Nat.even m0 = true ->
  exists g', Z.of_nat g' = (Z.of_nat G - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0)%Z /\
  SA p (map N.to_nat (lTkA l)) (Z.to_nat gA) (Z.to_nat gB) 0 Fb0 R0 -[tm]->+
  lin3w_wipe.CHr (resN (LE l (FbQ p c K ka gA gB 0 Fb0 k)) (map (chk ka) (seq 1 k))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R0).
Proof using Hm HR HW.
  intros HF HG Hg0 Hroom H2 He. pose proof (OldOK_all ka ltac:(lia)) as HO. pose proof HR as (_ & HN & HL & _).
  destruct (fits_even m0 l H2 He HN HL) as (FT & _ & IK & _).
  assert (HP : (1 <= P0)%nat) by (unfold P0K; lia).
  assert (Hi : (2 <= i0K ka)%nat) by (unfold i0K; lia).
  destruct (lin3d31_death.death_casc_E P0 HP (resN (LE l (FbQ p c K ka gA gB 0 Fb0 k)) (map (chk ka) (seq 1 k))) 2 G R0 Hroom) as (g' & Eg & Hd).
  exists g'. split; [exact Eg|].
  eapply progress_trans; [|exact Hd].
  eapply progress_evstep_trans; [exact (even_res_real m0 l H2 He HR jw0 j0 Fb0 R0 HW HF HG)|].
  rewrite (lin3e77_rold.RoldE_struct m0 l Hm HR jw0 j0 Fb0 R0 HW HG H2 He), Hg0.
  replace (i0K ka - 1) with (S (i0K ka - 2)) by lia. rewrite oldM_memR1.
  eapply evstep_trans; [exact (old_loop1 ka (S (i0K ka - 2)) ltac:(lia) HO ltac:(lia) _ _)|].
  replace (S (i0K ka - 2)) with (i0K ka - 1) by lia. rewrite (chunks_join1 ka _ _ ltac:(lia) Hi).
  replace (i0K ka - 1 + S (k - i0K ka)) with k by lia. apply evstep_refl.
Qed.
End Irr.
Local Open Scope Z_scope.
