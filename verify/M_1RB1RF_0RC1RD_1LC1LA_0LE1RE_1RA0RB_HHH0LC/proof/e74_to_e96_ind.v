(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb
 d27_to_d36_late d27_to_s14_ffast e0_to_e0_fastphi e17_to_e54_endl e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e50_to_e54_e3end e50_to_e87_run
 e56_to_e71_step e56_to_e84_odd e63_to_e72_lev e68_to_e70_alg e70_to_e84_gen e72_to_e76_num e74_to_e76_ev e74_to_e91_irr e77_to_e98_inst e78_to_e89_e83
 r2_to_r6_sym r_to_t_count.
From L3 Require lin3e75_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e74_seq.
Import lin3e56_memo lin3e72_ind lin3e22_stop.
Definition winsN (n jw : nat) : bool := winsB (lp (seqL n)) (n + 6) jw (n + 3) ((jw + 2) / 2).
Definition jwN (n : nat) : nat := if Nat.even n then (n + 7)%nat else (n + 6)%nat.
Section Seq.
Variable n : nat.
Local Notation p := (lp (seqL n)).
Lemma winsN_eq jw : winsN n jw = true -> winsB p (S n + 5) jw (S n + 2) ((jw + 2) / 2) = true.
Proof. unfold winsN. replace (S n + 5)%nat with (n + 6)%nat by lia. replace (S n + 2)%nat with (n + 3)%nat by lia. exact (fun H => H). Qed.
End Seq.
End lin3e74_seq.

Module lin3e75_all.
Import lin3e65_const lin3e69_seq lin3e56_memo lin3e72_ind lin3e72_join lin3e74_seq lin3e75_word.
Lemma e75_lin n : (N.of_nat n + 1 <= 4 ^ N.of_nat n)%N.
Proof.
  induction n as [|n IH]; [cbn; lia|]. rewrite Nat2N.inj_succ, N.pow_succ_r'. lia.
Qed.
Lemma seq_sizes n : forall jw, (n + 6 <= jw)%nat -> (jw <= n + 7)%nat ->
  Base (lp (seqL n)) (n + 6) jw /\ (N.of_nat (S (lp (seqL n))) <= 3 * 4 ^ N.of_nat (n + 4))%N.
Proof.
  intros jw J1 J2. destruct (memo_seq_closed n) as (_ & HN & HL & _).
  pose proof (lev_pa (S n) (seqL n) ltac:(lia) HN HL) as Pa.
  pose proof (lev_a4 (S n) (seqL n) ltac:(lia) HN HL) as A4.
  pose proof (e75_lin n) as Ln.
  assert (Hq : Z.of_N (4 ^ N.of_nat n) = 4 ^ Z.of_nat n) by (rewrite N2Z.inj_pow, nat_N_Z; reflexivity).
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in A4 by lia.
  assert (E6 : (4 ^ N.of_nat (n + 6) = 4096 * 4 ^ N.of_nat n)%N).
  { replace (n + 6)%nat with (6 + n)%nat by lia. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. }
  assert (E4 : (4 ^ N.of_nat (n + 4) = 256 * 4 ^ N.of_nat n)%N).
  { replace (n + 4)%nat with (4 + n)%nat by lia. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. }
  unfold Base. rewrite E6, E4.
  set (q := (4 ^ N.of_nat n)%N) in *. set (qz := 4 ^ Z.of_nat n) in *. set (a := aL (S n)) in *. set (p := lp (seqL n)) in *.
  clearbody q qz a p. repeat split; lia.
Qed.
Theorem wins_all n : winsN n (jwN n) = true.
Proof.
  unfold winsN, jwN. destruct (Nat.even n) eqn:Ev.
  - apply Nat.even_spec in Ev. destruct Ev as [h' Eh].
    destruct (seq_sizes n (n + 7) ltac:(lia) ltac:(lia)) as [HB Hp].
    replace ((n + 7 + 2) / 2)%nat with (h' + 1 + 3)%nat by (rewrite Eh; apply Nat.div_unique with 1%nat; lia).
    replace (n + 3)%nat with (S (2 * (h' + 1))) by lia. replace (n + 7)%nat with (2 * (h' + 1) + 5)%nat in * by lia.
    apply wins_odd; [lia | exact HB |]. replace (S (S (2 * (h' + 1)))) with (n + 4)%nat by lia. exact Hp.
  - assert (Od : Nat.odd n = true) by (unfold Nat.odd; rewrite Ev; reflexivity).
    apply Nat.odd_spec in Od. destruct Od as [h' Eh].
    destruct (seq_sizes n (n + 6) ltac:(lia) ltac:(lia)) as [HB Hp].
    replace ((n + 6 + 2) / 2)%nat with (h' + 2 + 2)%nat by (rewrite Eh; apply Nat.div_unique with 1%nat; lia).
    replace (n + 3)%nat with (2 * (h' + 2))%nat by lia.
    assert (EJ : (2 * (h' + 2) + 3)%nat = (n + 6)%nat) by lia.
    pose proof (wins_even (h' + 2) (lp (seqL n)) (n + 6) ltac:(lia)) as W. rewrite EJ in W.
    replace (S (2 * (h' + 2))) with (n + 4)%nat in W by lia. exact (W HB Hp).
Qed.
End lin3e75_all.

Module lin3e77_rold.
Import lin3e23_body lin3e23_seq lin3e65_lock lin3e69_easy lin3e56_memo lin3e63_step lin3e74_cyc lin3e69_stop lin3e76_gap lin3e76_res lin3e36_res lin3e29_chain
 lin3e71_step lin3e22_stop.
Local Open Scope nat_scope.
Fixpoint oldM (ka p g0 : nat) (R0 : side) (j : nat) : side :=
  match j with
  | O => R0
  | S j' => lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(match j' with O => g0 | S _ => 4 + N.to_nat (GK ka j') end) *> oldM ka p g0 R0 j'
  end.
#[local] Set Default Proof Using "All".
Section Rold.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation ka := (m0 + 2)%nat.
Variables (jw j0 : nat) (Fb0 : N) (R0 : side).
Hypothesis HW : winsB p (m0 + 5) jw (m0 + 2) j0 = true.
Hypothesis HG : Good m0 l 0 Fb0.
Local Notation g0 := (Z.to_nat (gapZ p c K (m0 + 2) gA gB Fb0 0)).
Lemma RS_old j : (j <= k)%nat -> RS p gAn gBn (xqN (m0 + 2)) 0 Fb0 R0 j = oldM ka p g0 R0 j.
Proof.
  pose proof HR as (_ & HN & HL & HNA). pose proof HN as (Hp & HgA & HgB & HC).
  pose proof (k_le m0 l Hm HN HL) as KL.
  pose proof (RS_gap p c K (m0 + 2) gA gB (lNA l) 0 (m0 + 5) jw j0 k Fb0 Hp HgA HgB HC (kOK_KfL p Hp) HW ltac:(lia) ltac:(lia) ltac:(lia)
                (body_real m0 l Hm HN HL HNA Fb0 HG) R0) as HRG.
  induction j as [|j IH]; intro Hj; [reflexivity|].
  rewrite (HRG j ltac:(lia)), (IH ltac:(lia)). cbn [oldM]. do 2 f_equal.
  destruct j as [|i]; [reflexivity|]. rewrite (gap_nat m0 l Hm HN HL Fb0 i ltac:(lia)). reflexivity.
Qed.
Theorem RoldS_struct s : (1 <= s)%nat -> (s <= k)%nat ->
  RoldS p c K (m0 + 2) gA gB Fb0 s 4 R0 = [S0]^^(N.to_nat (GK ka s)) *> oldM ka p g0 R0 s.
Proof.
  intros H1 H2. pose proof HR as (_ & HN & HL & _). unfold RoldS. rewrite (RS_old s H2).
  replace s with (S (s - 1)) at 1 by lia. rewrite (gap_nat m0 l Hm HN HL Fb0 (s - 1) ltac:(lia)).
  replace (S (s - 1)) with s by lia. do 2 f_equal. lia.
Qed.
Theorem RoldO_struct : Nat.odd m0 = true ->
  RoldO m0 l Fb0 R0 = [S0]^^(N.to_nat (GK ka (i0K ka - 1))) *> oldM ka p g0 R0 (i0K ka - 1).
Proof.
  intro Ho. pose proof HR as (_ & HN & HL & _). destruct (fits_odd m0 l Hm HN HL Ho) as (_ & I4 & IK).
  unfold RoldO. apply RoldS_struct; lia.
Qed.
Theorem RoldE_struct : (2 <= m0)%nat -> Nat.even m0 = true ->
  RoldE m0 l Fb0 R0 = [S0]^^(N.to_nat (GK ka (i0K ka - 1))) *> oldM ka p g0 R0 (i0K ka - 1).
Proof.
  intros H2 He. pose proof HR as (_ & HN & HL & _). destruct (fits_even m0 l H2 He HN HL) as (_ & I4 & IK & _).
  unfold RoldE. apply RoldS_struct; lia.
Qed.
End Rold.
#[local] Unset Default Proof Using.
End lin3e77_rold.

Module lin3e78_real.
Import lin3r_rules lin3r_round lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d26_debris lin3d27_death lin3e13_turn lin3e23_body lin3e23_seq
 lin3e25_body lin3e65_lock lin3e35_kap lin3e56_memo lin3e63_step lin3e74_cyc lin3e76_gap lin3e76_res lin3e36_res lin3e29_chain lin3e16_res
 lin3e71_step lin3e22_stop lin3e78_old.
Local Open Scope Z_scope. Local Open Scope nat_scope.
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
End lin3e78_real.

Module lin3e78_seq.
Import lin3r_rules lin3r_round lin3k_phi lin3d18_frame lin3d25_comp lin3d26_debris lin3d27_death lin3e22_chk lin3e23_seq lin3e25_body lin3e65_const
 lin3e65_lock lin3e69_seq lin3e35_kap lin3e56_memo lin3e63_step lin3e72_ind lin3e72_join lin3e74_cyc lin3e74_c0 lin3e74_run lin3e74_seq lin3e76_stop
 lin3e76_gap lin3e76_res lin3e36_res lin3e29_chain lin3e16_res lin3e23_end lin3e71_step lin3e75_all lin3e78_old lin3e78_word lin3e78_real.
Lemma gap0_real m0 l : (1 <= m0)%nat -> RealL m0 l -> lNA l <= WB (lp l) - 2 ->
  gapZ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l)
       (Z.to_N (lin3e23_end.Fb1Z (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l))) 0 = 4 + Z.of_N (GK (m0 + 2) 0).
Proof.
  intros Hm HR HNA. pose proof HR as (_ & HN & HL & _).
  destruct (good0_1 m0 l Hm HR HNA) as [G1 _].
  pose proof (Fb1_val m0 l Hm HR HNA) as EF. destruct (EV0_bd m0 l Hm HR HNA) as [_ ED].
  pose proof (GK_val m0 l Hm HN HL 0) as EG. change (16 ^ Z.of_nat 0) with 1 in EG.
  pose proof (P4_L m0 l Hm HN HL) as PL. pose proof (lev_pa m0 l Hm HN HL) as Pa.
  unfold gapZ. cbn [FbQ]. rewrite (gK_val m0 l Hm HN HL), Z2N.id by lia. rewrite EF.
  replace ((1440 * aL m0 + 828) * 1) with (828 + 1440 * aL m0) in EG by ring.
  set (w := 4 ^ Z.of_nat (lp l) * (828 + 1440 * aL m0)) in *.
  set (e0 := EvEK (lp l) (lin3e23_end.x0N (m0 + 2))) in *. set (e1 := EvEK (lp l) (xqN (m0 + 2) 0)) in *.
  set (g := Z.of_N (GK (m0 + 2) 0)) in *. set (pp := 4 ^ Z.of_nat (lp l)) in *. clearbody w e0 e1 g pp. lia.
Qed.
Section Seq.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation k := (kOf (seqL n)).
Local Notation KAc := (map N.to_nat (lTkA (seqL n))).
Local Notation ka := (S n + 2)%nat.
Local Notation P0 := (P0K (S n + 2)).
Local Notation Fb1 := (Z.to_N (lin3e23_end.Fb1Z (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n)))).
Local Notation G0 := (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (KfL (lp (seqL n))) (S n + 2))).
Local Notation FbsS := (FbQ (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n)) 0 Fb1 (kOf (seqL n))).
Local Notation gfar Fb0 := (gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0).
Theorem start_death_odd Fb0 R : Nat.even n = true -> Fin R -> Good0 (S n) l Fb0 ->
  lin3d27_death.Kd P0 + lin3d25_comp.Uout P0 + 4 <= gfar Fb0 ->
  exists g', Z.of_nat g' = gfar Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  lin3e23_end.Start p KAc G0 Fb0 R -[tm]->+
  lin3w_wipe.CHr (resN (LOd (S n) l Fb1) (map (chk ka) (seq 0 k))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R).
Proof.
  intros He HF HG Hroom. pose proof (OldOK_all ka ltac:(lia)) as HO. assert (Ho : Nat.odd (S n) = true) by (rewrite Nat.odd_succ; exact He).
  pose proof (wins_all n) as HW.
  pose proof (lin3d27_death.Kd_nonneg P0) as K0.
  assert (U0 : 0 <= lin3d25_comp.Uout P0) by (apply lin3d18_frame.UO_nonneg; [right; reflexivity | pose proof (Lp_pos P0); lia]).
  assert (E4 : Z.to_nat (gfar Fb0) = (4 + (Z.to_nat (gfar Fb0) - 4))%nat) by lia.
  assert (HR0 : lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gfar Fb0)) *> R = lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(4 + (Z.to_nat (gfar Fb0) - 4)) *> R)
    by (rewrite <- E4; reflexivity).
  assert (Hroom' : lin3d27_death.Kd P0 <= Z.of_nat (Z.to_nat (gfar Fb0) - 4) - lin3d25_comp.Uout P0) by lia.
  destruct (death_odd (S n) l ltac:(lia) (memo_seq_closed n) (jwN n) _ Fb1 _ R (Z.to_nat (gfar Fb0) - 4)
              (winsN_eq n _ HW) (Fin_R1 (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) Fb0 R HF)
              (good0_1 (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n)) HO
              (gap0_real (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n))
              HR0 Hroom' Ho) as (g' & Eg & Hrun).
  exists g'. split; [lia|].
  eapply progress_trans; [exact (start_SA (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) (jwN n) _ Fb0 R (winsN_eq n _ HW) (gsb_seq n) HF HG)|].
  exact Hrun.
Qed.
Theorem start_death_even Fb0 R : Nat.odd n = true -> Fin R -> Good0 (S n) l Fb0 ->
  lin3d27_death.Kd P0 + lin3d25_comp.Uout P0 + 4 <= gfar Fb0 ->
  exists g', Z.of_nat g' = gfar Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  lin3e23_end.Start p KAc G0 Fb0 R -[tm]->+
  lin3w_wipe.CHr (resN (LE l FbsS) (map (chk ka) (seq 0 (S k)))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R).
Proof.
  intros Ho HF HG Hroom. pose proof (OldOK_all ka ltac:(lia)) as HO. destruct (n_ev n Ho) as [N2 Ne].
  pose proof (wins_all n) as HW.
  pose proof (lin3d27_death.Kd_nonneg P0) as K0.
  assert (U0 : 0 <= lin3d25_comp.Uout P0) by (apply lin3d18_frame.UO_nonneg; [right; reflexivity | pose proof (Lp_pos P0); lia]).
  assert (E4 : Z.to_nat (gfar Fb0) = (4 + (Z.to_nat (gfar Fb0) - 4))%nat) by lia.
  assert (HR0 : lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gfar Fb0)) *> R = lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(4 + (Z.to_nat (gfar Fb0) - 4)) *> R)
    by (rewrite <- E4; reflexivity).
  assert (Hroom' : lin3d27_death.Kd P0 <= Z.of_nat (Z.to_nat (gfar Fb0) - 4) - lin3d25_comp.Uout P0) by lia.
  destruct (death_even (S n) l ltac:(lia) (memo_seq_closed n) (jwN n) _ Fb1 _ R (Z.to_nat (gfar Fb0) - 4)
              (winsN_eq n _ HW) (Fin_R1 (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) Fb0 R HF)
              (good0_1 (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n)) HO
              (gap0_real (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n))
              HR0 Hroom' N2 Ne _ eq_refl) as (g' & Eg & Hrun).
  exists g'. split; [lia|].
  eapply progress_trans; [exact (start_SA (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) (jwN n) _ Fb0 R (winsN_eq n _ HW) (gsb_seq n) HF HG)|].
  exact Hrun.
Qed.
End Seq.
End lin3e78_seq.

Module lin3e84_even.
Import lin3r_rules lin3c3_marker lin3d16_seeds lin3d25_train lin3d26_debris lin3d27_death lin3d38_level0 lin3e16_child lin3e23_body lin3e25_body
 lin3e57_fun lin3e65_const lin3e69_lci lin3e69_easy lin3e69_seq lin3e56_memo lin3e63_step lin3e67_step lin3e70_chk lin3e70_step lin3e70_real
 lin3e71_step lin3e72_run lin3e72_join lin3e73_lke lin3e70_next lin3e84_gen lin3e84_odd.
#[local] Set Default Proof Using "All".
Section Even.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation kk := (kOf l).
Local Notation F := (FF (2 * lp l + 4)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation KBc := (map N.to_nat (lTkB l)).
Local Notation K1 := (K1Z (lp l) (lc l) (kOf l) (lgA l) (lgB l) ++ map N.to_nat (lTkA l)).
Local Notation l' := (nextE (S m0) l).
Local Notation p' := (4 * lp l + 10)%nat.
Lemma real_nextE : RealL (S m0) l'. Proof. exact (stepE_closed m0 l Hm He HR). Qed.
Lemma evC_real : evC p c kk gA gB (lNA l) 0 = true.
Proof. destruct HR as (_ & HN & HL & HNA). exact (evC_all m0 l Hm He HN HL HNA). Qed.
Lemma lock_even : 15 * tAzE l - tpE15 p c kk gA gB = 15 * eAz (S m0).
Proof.
  destruct HR as (HS & HN & HL & HNA).
  pose proof (runE_all m0 l Hm He HN HL HNA) as HB.
  pose proof (evenC_run m0 (WE m0) l (proj1 HL) HB) as HC.
  pose proof HN as (_ & _ & _ & HCs).
  exact (lockEB_eq _ _ (lock_from_LCIE m0 (WE m0) l HN HL HC (LCIE_all m0 l (proj1 HL) HCs))).
Qed.
Theorem preI_even (t : Z) : F * F + 6 <= t ->
  PreI K1 (pk (S (S m0))) (Z.to_N (tAzE l)) (Z.to_N t) (t - tAzE l + eAz (S m0)).
Proof.
  intro Ht. pose proof HR as (HS & HN & HL & HNA). destruct HS as (HKA & HKB & MA & MB & _).
  destruct (prefE m0 l Hm He HN HL t Ht) as [HT HRm].
  pose proof evC_real as HC0. pose proof (chC_all m0 l Hm He HN HL) as HCh.
  pose proof lock_even as HLk.
  pose proof (LN_allE l) as LN. apply Z.eqb_eq in LN.
  pose proof (lev_p m0 l ltac:(lia) HN HL) as Ep.
  assert (HF0 : 0 <= F * F) by nia.
  intros G X HX.
  destruct (pre_childE p c kk gA gB (lNA l) 0 (WE m0) KAc KBc HKA HKB MA (MB O) (Z.to_N t) G X HC0 HT HCh HRm HX)
    as (sf & nf & gf & HsL & EU & Eg & EN & Rn).
  rewrite (Qn_pk m0 p Ep) in HsL, Eg, Rn.
  exists (N.to_nat sf), nf, gf. split; [exact HsL|]. split; [|split].
  - rewrite Z2N.id in Eg by lia. lia.
  - rewrite Z2N.id by lia. lia.
  - rewrite <- !app_assoc. exact Rn.
Qed.
Definition cFzE : Z := tAzE l + 8 * LN_ p' - 3 * Z.of_nat p' + 178 * aL (S m0) + 53.
Theorem pinch_even (a : N) (G : nat) X : cFzE <= Z.of_N a -> Fin X ->
  Barr0 (retS (map N.to_nat (skipn 2 (lTkA l'))) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  lin3e23_end.Start (lp l') (map N.to_nat (lTkA l')) (Z.to_N (6 * LN_ p' - 298 * aL (S m0) - 122)) (Z.to_N (Z.of_N a - cFzE))
    (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. destruct real_nextE as (HS' & HN' & HL' & HNA').
  pose proof HR as (HS & HN & HL & HNA). pose proof HS as (HKA & HKB & MA & MB & _).
  pose proof (tA_lbE m0 l Hm He HN HL) as HtA.
  assert (HF0 : 0 <= F * F) by nia.
  assert (Hm' : (1 <= S m0)%nat) by lia.
  pose proof (lev_Q (S m0) l' ltac:(first [exact Hm' | exact HN' | exact HL']) ltac:(first [exact HL' | exact HN'])) as EQ. cbn [lp nextE] in EQ.
  destruct (lev_U (S m0) l' Hm' HN' HL') as (EU1 & EU0 & EKd). cbn [lp nextE] in EU1, EU0, EKd.
  destruct (lev_Gs (S m0) l' Hm' HN' HL') as (HGs & EGs). cbn [lp nextE] in HGs, EGs.
  pose proof (lev_Lp (S m0) l' Hm' HN' HL') as HLp. cbn [lp nextE] in HLp.
  pose proof (lev_pa (S m0) l' Hm' HN' HL') as Pa. cbn [lp nextE] in Pa.
  pose proof (lev_p m0 l ltac:(lia) HN HL) as Ep.
  pose proof (lvK m0 p Ep) as EK. apply Z.eqb_eq in EK. rewrite Uo_eq, Kt_eq in EK.
  replace (4 * p + 11 - 1)%nat with p' in EK by lia.
  pose proof (lvU m0 p Ep) as HzA. apply Z.leb_le in HzA. rewrite Uo_eq in HzA.
  replace (4 * p + 11)%nat with (pk (S (S m0))) in HzA by lia.
  destruct (level_closed (S m0)) as (_ & _ & _ & HAe & HBe & _). cbv zeta in HAe, HBe.
  assert (EP : (pk (S (S m0)) - 1 = p')%nat) by lia.
  set (e := Z.of_N (a + 2) - tAzE l + eAz (S m0)).
  assert (Htp3 : (3 <= Z.to_N (tpzE (S m0) l))%N) by (unfold tpzE, eBz, eAz, aL; lia).
  assert (HtA3 : (3 <= Z.to_N (tAzE l))%N) by lia.
  destruct (evC_facts _ _ _ _ _ _ _ evC_real) as (_ & _ & _ & _ & _ & Haff & HmR0 & _).
  assert (HK1 : Forall (le 2%nat) K1).
  { unfold K1Z. apply Forall_app. split; [|exact HKA]. cbn [app].
    apply Forall_cons; [apply le_n|]. apply Forall_cons; [lia|]. apply dstk_ge2. }
  assert (PA : PreI K1 (pk (S (S m0))) (Z.to_N (tAzE l)) (Z.to_N (tAzE l)) (eAk (S (S m0)))).
  { pose proof (preI_even (tAzE l) HtA) as H. replace (tAzE l - tAzE l + eAz (S m0)) with (eAk (S (S m0))) in H by (rewrite HAe; unfold eAz, aL; lia).
    exact H. }
  assert (LBA : Z.of_N (Z.to_N (tpzE (S m0) l)) - Z.of_N (Z.to_N (tAzE l)) = eBk (S (S m0)) - eAk (S (S m0))).
  { rewrite HAe, HBe. unfold tpzE, eBz, eAz, aL in *. clear - EQ Ep HtA3 Htp3 Pa;lia. }
  assert (PT : PreI K1 (pk (S (S m0))) (Z.to_N (tAzE l)) (a + 2) e).
  { pose proof (preI_even (Z.of_N (a + 2)) ltac:(unfold cFzE, eAz in *; lia)) as H. rewrite N2Z.id in H. exact H. }
  pose proof (pinch_gap (S m0) K1 (Z.to_N (tpzE (S m0) l)) (Z.to_N (tAzE l)) HK1 Htp3 HtA3 PA LBA HzA HGs a e G X PT) as R.
  rewrite EP in R.
  specialize (R ltac:(unfold e, cFzE, eAz in *; (clear - EGs EK Ha HtA3 Htp3 Pa;lia)) ltac:(unfold e, cFzE, eAz in *; (clear - EK EKd EQ EU0 Ep Ha HtA3 Htp3;lia)) HX).
  destruct HN as (Hp & HgA & HgB & HCs).
  assert (ED : map N.to_nat (deb p c gA gB kk) = dstk (map (mA p (Z.to_nat gA) (Z.to_nat gB)) (seq 0 kk))).
  { apply (deb_dstk p c gA gB Hp HgA HgB HCs). exact Haff. }
  assert (ER : N.to_nat (reTokE l) = (3 + Z.to_nat (mRE p c kk gA gB))%nat) by (unfold reTokE; lia).
  assert (EK1 : map N.to_nat (skipn 2 (lTkA l')) = K1).
  { cbn [lTkA nextE]. unfold nTkAe. cbn [app skipn]. unfold K1Z. rewrite !map_cons, map_app, ED, ER. reflexivity. }
  assert (EKA : map N.to_nat (lTkA l') = [2%nat; N.to_nat (Z.to_N (tpzE (S m0) l))] ++ K1).
  { cbn [lTkA nextE]. unfold nTkAe. cbn [app map]. unfold K1Z. rewrite map_app, ED, ER. reflexivity. }
  rewrite EK1, EKA. cbn [lp nextE].
  replace (Z.to_N (6 * LN_ p' - 298 * aL (S m0) - 122)) with (N.of_nat (GsP (S m0))) by (rewrite <- EGs, <- nat_N_Z, N2Z.id; reflexivity).
  replace (Z.to_N (Z.of_N a - cFzE)) with (Z.to_N (e - Kturn p' - Kd p')) by (unfold e, cFzE, eAz; (clear - EK EKd EQ EU0 Ep Hp HtA3 Htp3;lia)).
  exact R.
Qed.
End Even.
End lin3e84_even.

Module lin3e84_seq.
Import lin3r_rules lin3c3_marker lin3d38_level0 lin3e22_chk lin3e23_body lin3e25_body lin3e65_const lin3e65_lock lin3e69_lci lin3e56_memo lin3e63_step
 lin3e67_step lin3e70_step lin3e72_ind lin3e74_cyc lin3e72_join lin3e74_c0 lin3e74_run lin3e84_odd lin3e84_even.
Definition pinchK (n : nat) : list N := skipn 2 (lTkA (seqL (S n))).
Definition tAS (n : nat) : Z := if Nat.even n then tAz (seqL n) else tAzE (seqL n).
Definition tpS (n : nat) : Z := tAS n + eBz (S (S n)) - eAz (S (S n)).
Definition cFS (n : nat) : Z :=
  tAS n + 8 * LN_ (lp (seqL (S n))) - 3 * Z.of_nat (lp (seqL (S n))) + 178 * aL (S (S n)) + 53.
Definition thrS (n : nat) : Z :=
  cFS n + EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2)) + 6 * Z.of_nat (lp (seqL (S n))) + 20.
Lemma lp_S n : lp (seqL (S n)) = (4 * lp (seqL n) + 10)%nat.
Proof. cbn [seqL]. destruct (Nat.even n); reflexivity. Qed.
Lemma odd_S n : Nat.even n = true -> Nat.odd (S n) = true.
Proof. intro H. rewrite Nat.odd_succ. exact H. Qed.
Lemma even_S n : Nat.even n = false -> Nat.even (S n) = true /\ (2 <= S n)%nat.
Proof.
  intro H. split.
  - rewrite Nat.even_succ. unfold Nat.odd. rewrite H. reflexivity.
  - destruct n as [|n]; [discriminate | lia].
Qed.
Theorem pinch_seq n (a : N) (G : nat) X : cFS n <= Z.of_N a -> Fin X ->
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  lin3e23_end.Start (lp (seqL (S n))) (map N.to_nat (lTkA (seqL (S n))))
    (Z.to_N (lin3e23_end.G0Z (lp (seqL (S n))) (KfL (lp (seqL (S n)))) (S (S n) + 2))) (Z.to_N (Z.of_N a - cFS n))
    (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. rewrite (G0_seq (S n)). pose proof (memo_seq_closed n) as HR.
  unfold cFS, tAS, pinchK in *. rewrite lp_S in *. cbn [seqL] in *.
  destruct (Nat.even n) eqn:En.
  - exact (pinch_odd (S n) (seqL n) ltac:(lia) (odd_S n En) HR a G X Ha HX).
  - destruct (even_S n En) as [He H2].
    exact (pinch_even (S n) (seqL n) H2 He HR a G X Ha HX).
Qed.
Theorem top_token n : lTkA (seqL (S n)) = 2%N :: Z.to_N (tpS n) :: pinchK n.
Proof.
  unfold pinchK, tpS, tAS. cbn [seqL]. destruct (Nat.even n); reflexivity.
Qed.
Theorem good0_iff n (a : N) : cFS n <= Z.of_N a ->
  (Good0 (S (S n)) (seqL (S n)) (Z.to_N (Z.of_N a - cFS n)) <-> thrS n <= Z.of_N a).
Proof.
  intro Ha. pose proof (memo_seq_closed (S n)) as HR.
  destruct (EV0_bd (S (S n)) (seqL (S n)) ltac:(lia) HR (na_seq (S n))) as [EB _].
  pose proof HR as (_ & HN & HL & _).
  pose proof (Q_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as QB.
  assert (P1 : 1 <= 4 ^ Z.of_nat (lp (seqL (S n)))) by (apply (Z.pow_le_mono_r 4 0); lia).
  unfold Good0, thrS.
  set (ev := EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2))) in *.
  set (qq := 16 ^ Z.of_nat (lp (seqL (S n)))) in *. set (pp := 4 ^ Z.of_nat (lp (seqL (S n)))) in *.
  clearbody ev qq pp. split; [intros [H1 H2] | intro H; split]; lia.
Qed.
Lemma pinchK_odd n : Nat.even n = true ->
  pinchK n = deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n)) ++ lTkA (seqL n).
Proof. intro E. unfold pinchK. cbn [seqL]. rewrite E. reflexivity. Qed.
Lemma pinchK_even n : Nat.even n = false ->
  pinchK n = [2%N; reTokE (seqL n)] ++ deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n)) ++ lTkA (seqL n).
Proof. intro E. unfold pinchK. cbn [seqL]. rewrite E. reflexivity. Qed.
Lemma cFS_even n : Nat.even n = false ->
  cFS n = tAzE (seqL n) + 8 * LN_ (4 * lp (seqL n) + 10) - 3 * Z.of_nat (4 * lp (seqL n) + 10) + 178 * aL (S (S n)) + 53.
Proof. intro E. unfold cFS, tAS. rewrite lp_S, E. reflexivity. Qed.
Lemma thr_ge n : cFS n <= thrS n.
Proof.
  pose proof (memo_seq_closed (S n)) as HR.
  destruct (EV0_bd (S (S n)) (seqL (S n)) ltac:(lia) HR (na_seq (S n))) as [EB _].
  pose proof HR as (_ & HN & HL & _).
  pose proof (Q_big (S (S n)) (seqL (S n)) ltac:(lia) HN HL) as QB.
  unfold thrS.
  set (ev := EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2))) in *.
  set (qq := 16 ^ Z.of_nat (lp (seqL (S n)))) in *. clearbody ev qq. lia.
Qed.
End lin3e84_seq.

Module lin3e91_chain.
Import lin3b1_jump lin3c3_marker lin3d25_comp lin3d26_debris lin3d27_death lin3d38_level0 lin3e65_lock lin3e35_kap lin3e63_step lin3e72_ind
 lin3e72_join lin3e74_cyc lin3e74_c0 lin3e76_res lin3r_rules lin3r_round lin3e22_chk lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e56_memo
 lin3e78_old lin3e16_res lin3e79_room lin3e84_seq lin3e78_seq.
Definition DthO (n : nat) (Fb1 : N) (i cnt gd : nat) (R : side) : Q * tape :=
  lin3w_wipe.CHr (resN (LOd (S n) (seqL n) Fb1) (map (chk (S n + 2)) (seq i cnt)))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K (S n + 2)) 2)) (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^gd *> R).
Definition DthE (n : nat) (Fb1 : N) (i cnt gd : nat) (R : side) : Q * tape :=
  lin3w_wipe.CHr (resN (LE (seqL n) (FbQ (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n)) 0 Fb1 (kOf (seqL n))))
                       (map (chk (S n + 2)) (seq i cnt)))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K (S n + 2)) 2)) (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^gd *> R).
Definition Fb1R (n : nat) : N :=
  Z.to_N (lin3e23_end.Fb1Z (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n))).
Definition gfar (n : nat) (Fb0 : N) : Z := gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0.
Definition thrD (n : nat) : Z := cFS n + roomNeed (S n).
Lemma roomNeed_eq n : roomNeed n = 10 * Z.of_N (LpN (P0K (S n + 2))) + EvEK (lp (seqL n)) (lin3e23_end.x0N (S n + 2)) + 6 * Z.of_nat (lp (seqL n)) + 20.
Proof.
  destruct (memo_seq_closed n) as (_ & HN & HL & _).
  pose proof (gK_val (S n) (seqL n) ltac:(lia) HN HL (lin3e23_end.x0N (S n + 2)) 0) as E.
  unfold gK in E. unfold roomNeed. cbv zeta. change (Z.of_N 0) with 0 in E. lia.
Qed.
Lemma thrD_ge n : thrS n <= thrD n.
Proof. unfold thrD, thrS. rewrite roomNeed_eq. lia. Qed.
Lemma reg_prem n (a : N) : thrD n <= Z.of_N a ->
  cFS n <= Z.of_N a /\ Good0 (S (S n)) (seqL (S n)) (Z.to_N (Z.of_N a - cFS n)) /\
  lin3d27_death.Kd (P0K (S (S n) + 2)) + lin3d25_comp.Uout (P0K (S (S n) + 2)) + 4 <= gfar (S n) (Z.to_N (Z.of_N a - cFS n)).
Proof.
  intro H. pose proof (thrD_ge n) as T. pose proof (thr_ge n) as T2.
  assert (Hc : cFS n <= Z.of_N a) by lia.
  split; [exact Hc|]. split; [exact (proj2 (good0_iff n a Hc) ltac:(lia))|].
  apply room_all. unfold thrD in H. lia.
Qed.
Section Reg.
Variables (n : nat) (a : N) (G : nat) (X : side).
Hypothesis Ha : thrD n <= Z.of_N a.
Hypothesis HX : lin3e25_body.Fin X.
Local Notation Fb0 := (Z.to_N (Z.of_N a - cFS n)).
Local Notation P0 := (P0K (S (S n) + 2)).
Local Notation Rf := (mk6 *> [S0]^^G *> X).
Lemma Fin_Rf : lin3e25_body.Fin Rf.
Proof using HX. apply lin3e25_body.Fin_app; apply lin3e25_body.Fin_pow; exact HX. Qed.
Theorem pinch_death_e : Nat.even n = true ->
  exists gd : nat, Z.of_nat gd = gfar (S n) Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> Rf)) -[tm]->+
  DthE (S n) (Fb1R (S n)) 0 (S (kOf (seqL (S n)))) gd Rf.
Proof using Ha HX.
  intro He. destruct (reg_prem n a Ha) as (Hc & HG & Hroom).
  assert (Ho : Nat.odd (S n) = true) by (rewrite Nat.odd_succ; exact He).
  destruct (start_death_even (S n) Fb0 Rf Ho Fin_Rf HG Hroom) as (gd & Eg & R).
  exists gd. split; [exact Eg|]. exact (progress_trans _ _ _ _ (pinch_seq n a G X Hc HX) R).
Qed.
Theorem pinch_death_o : Nat.odd n = true ->
  exists gd : nat, Z.of_nat gd = gfar (S n) Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> Rf)) -[tm]->+
  DthO (S n) (Fb1R (S n)) 0 (kOf (seqL (S n))) gd Rf.
Proof using Ha HX.
  intro Ho. destruct (reg_prem n a Ha) as (Hc & HG & Hroom).
  assert (He : Nat.even (S n) = true) by (rewrite Nat.even_succ; exact Ho).
  destruct (start_death_odd (S n) Fb0 Rf He Fin_Rf HG Hroom) as (gd & Eg & R).
  exists gd. split; [exact Eg|]. exact (progress_trans _ _ _ _ (pinch_seq n a G X Hc HX) R).
Qed.
End Reg.
End lin3e91_chain.

Module lin3e74_stk.
Import lin3d26_debris lin3e23_body lin3e56_memo lin3e63_step lin3e72_ind lin3e72_join.
Section Stk.
Variable n : nat.
Local Notation l := (seqL n).
Local Notation p := (lp (seqL n)).
Local Notation k := (kOf (seqL n)).
Local Notation gAn := (Z.to_nat (lgA (seqL n))).
Local Notation gBn := (Z.to_nat (lgB (seqL n))).
Lemma deb_seq : map N.to_nat (deb p (lc l) (lgA l) (lgB l) k) = dstk (map (mA p gAn gBn) (seq 0 k)).
Proof.
  destruct (memo_seq_closed n) as (_ & (Hp & HgA & HgB & HC) & _).
  exact (deb_dstk p (lc l) (lgA l) (lgB l) Hp HgA HgB HC k (kStop_affL _ _ _ _)).
Qed.
End Stk.
End lin3e74_stk.

Module lin3e91_sweep.
Import lin3b1_jump lin3c3_marker lin3d24_leftend lin3d38_level0 lin3e63_step lin3e70_chk lin3e70_step lin3e72_ind lin3e72_join lin3e55_chk lin3e50_sweep
 lin3r_rules lin3r_round lin3t_round lin3e23_body lin3e25_body lin3e56_memo lin3e84_even lin3e84_seq lin3e74_stk lin3e77_real.
Lemma pinchK_ge2 n : Forall (le 2%nat) (map N.to_nat (pinchK n)).
Proof.
  destruct (memo_seq_closed (S n)) as ((HKA & _) & _).
  rewrite top_token in HKA. cbn [map] in HKA.
  apply Forall_inv_tail in HKA. apply Forall_inv_tail in HKA. exact HKA.
Qed.
Lemma forallb_of K : Forall (le 2%nat) (map N.to_nat K) -> forallb (N.leb 2) K = true.
Proof.
  induction K as [|t K IH]; intro H; [reflexivity|]. cbn [map] in H. cbn [forallb].
  apply andb_true_intro. split; [apply N.leb_le; pose proof (Forall_inv H); lia | apply IH, (Forall_inv_tail H)].
Qed.
Theorem leftO n : Nat.even n = true -> LbotO (seqL n) = ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Proof.
  intro E. unfold LbotO. rewrite (pinchK_odd n E), map_app, deb_seq, <- app_assoc. reflexivity.
Qed.
Theorem leftE n Fb : Nat.even n = false -> LbotE (seqL n) Fb = ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Proof.
  intro E. destruct (even_S n E) as [He H2n]. pose proof (memo_seq_closed n) as HR.
  destruct (evC_facts _ _ _ _ _ _ _ (evC_real (S n) (seqL n) H2n He HR)) as (_ & _ & _ & _ & _ & _ & HmR0 & _).
  unfold LbotE, lin3e55_chk.LAZ. rewrite (pinchK_even n E), !map_app, deb_seq. cbn [map app].
  replace (N.to_nat (reTokE (seqL n))) with (3 + Z.to_nat (mRE (lp (seqL n)) (lc (seqL n)) (kOf (seqL n)) (lgA (seqL n)) (lgB (seqL n))))%nat
    by (unfold reTokE; lia).
  rewrite <- lin3s3_vdesc.ls_app4. cbn [app]. rewrite <- app_assoc. reflexivity.
Qed.
Section Odd.
Variables (n : nat) (P : nat) (s c : N).
Hypothesis HP : (2 <= P)%nat.
Hypothesis Hs1 : (1 <= s)%N.
Hypothesis Hs2 : (s <= 2 * LpN P)%N.
Definition aO : N := (4 + 3 * s + c)%N.
Definition XO : side := retS (map N.to_nat (lin3s3_vdesc.vKN 1 (P - 2))) (rs (tl0 lin3e52_odd.WdV) 0inf).
Lemma freeO_some : lin3e52_odd.freeO (FVO P, s, c) (pinchK n) = Some (P, lin3e52_odd.tok s c).
Proof.
  cbn [lin3e52_odd.freeO].
  replace (Nat.leb 2 P) with true by (symmetry; apply Nat.leb_le; exact HP).
  replace (1 <=? s)%N with true by (symmetry; apply N.leb_le; exact Hs1).
  replace (s <=? 2 * lin3e0_fastphi.LpF P)%N with true by (symmetry; apply N.leb_le; rewrite lin3e0_fastphi.LpF_eq; exact Hs2).
  rewrite (forallb_of _ (pinchK_ge2 n)). reflexivity.
Qed.
Lemma Fin_XO : lin3e25_body.Fin XO.
Proof. apply lin3e53_link.Fin_retS. apply lin3e53_link.Fin_rs. Qed.
Theorem sweepO_pinch :
  lin3e50_sweep.rden (FVO P, s, c) (ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA)) 0inf -[tm]->+
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat aO) *> mk6 *> [S0]^^0 *> XO)).
Proof.
  pose proof (lin3e52_odd.freeO_ok _ _ _ _ freeO_some) as R.
  rewrite lin3e53_link.toksO_split in R by (unfold lin3e52_odd.tok; lia).
  replace (lin3e52_odd.tok s c - 2)%N with aO in R by (unfold lin3e52_odd.tok, aO; lia).
  exact R.
Qed.
End Odd.
Section Even.
Variables (P:nat) (q sp np:nat) (g:nat).
Definition aE : N := N.of_nat (7 + 3 * sp + np).
Definition XE : side := retS (lin3e51_blife.dstk (q - 1)) (rs [T0] ([S1] *> [S0]^^g *> lin3e52_even.fzV P 0inf)).
Lemma Fin_XE : lin3e25_body.Fin XE.
Proof.
  apply lin3e53_link.Fin_retS. rewrite rs_flat. apply lin3e25_body.Fin_app. apply (lin3e25_body.Fin_app [S1]).
  apply lin3e25_body.Fin_pow. apply lin3e53_q3.Fin_fzV.
Qed.
End Even.
End lin3e91_sweep.

Module lin3e96_ind.
Import lin3b1_jump lin3c3_marker lin3d24_leftend lin3e65_lock lin3e63_step lin3e72_ind lin3e76_res lin3e36_res lin3e50_sweep lin3r_round lin3t_round
 lin3k_phi lin3e23_seq lin3e25_body lin3e51_wakef lin3e56_memo lin3e84_seq lin3e77_real lin3e91_sweep lin3e91_chain.
Definition Lpin (n : nat) : side := ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Inductive far : Type :=
| FarO (P : nat)
| FarE (P q g : nat)
| FarI (Pb : nat) (g' : N) (P : nat).
Definition farS (f : far) : side :=
  match f with
  | FarO P => mk6 *> [S0]^^0 *> XO P
  | FarE P q g => mk6 *> [S0]^^0 *> XE P q g
  | FarI Pb g' P => fzB Pb ([S1] *> [S0]^^(N.to_nat g') *> lin3e52_even.fzV P 0inf)
  end.
Definition PinF (f : far) : Prop :=
  match f with
  | FarO P => (2 <= P)%nat
  | FarE P q g => (1 <= P)%nat /\ (2 <= q)%nat
  | FarI _ _ _ => False
  end.
Inductive swd : Type :=
| SwO (P : nat) (s c : N)
| SwE (P s c : nat) (Kp : list nat) (q sp np : nat) (U : list nat) (g : nat).
Definition swCfg (n : nat) (d : swd) : Q * tape :=
  match d with
  | SwO P s c => lin3e50_sweep.rden (FVO P, s, c) (Lpin n) 0inf
  | SwE P s c Kp q sp np U g =>
      cfgR (ls (Lpin n) (Kp ++ [O; np])) c (enc (fst (phiF (FVE P) s))) (tc (snd (phiF (FVE P) s)) *> 0inf)
  end.
Definition swForm (d : swd) : Prop :=
  match d with
  | SwO P s c => (2 <= P)%nat /\ (1 <= s)%N /\ (s <= 2 * LpN P)%N
  | SwE P s c Kp q sp np U g =>
      (1 <= P)%nat /\ (s <= Lp P - 1)%nat /\ Forall (le 2%nat) Kp /\ (2 <= q)%nat /\ (sp <= 2 * Lp q)%nat /\
      Forall (fun x => (x <= 1)%nat) U /\ lin3e52_even.fwK Kp = enc (2%nat :: U ++ [1%nat]) /\ phiO q sp = 2%nat :: U ++ [0%nat] /\
      (3 * S s + c + lin3e51_blife.clO q sp = 2 + (3 * sp + 21 + 8 * Lp (q - 1) + 4 * (q - 1) + g))%nat
  end.
Definition Fb0of (n : nat) (a : N) : N := Z.to_N (Z.of_N a - cFS n).
Lemma Fb0of_eq n a : Fb0of n a = Z.to_N (Z.of_N a - cFS n).
Proof. reflexivity. Qed.
Definition DthAt (m : nat) (Fb1 : N) (irr : bool) (gd : nat) (R : side) : Q * tape :=
  if Nat.even m
  then DthO m Fb1 (if irr then 1 else 0) (if irr then kOf (seqL m) - 1 else kOf (seqL m)) gd R
  else DthE m Fb1 (if irr then 1 else 0) (if irr then kOf (seqL m) else S (kOf (seqL m))) gd R.
Definition FbStop (m : nat) (Fb1 : N) : N :=
  FbQ (lp (seqL m)) (lc (seqL m)) (KfL (lp (seqL m))) (S m + 2) (lgA (seqL m)) (lgB (seqL m)) 0 Fb1 (kOf (seqL m)).
Definition Lres (m : nat) (Fb1 : N) : side :=
  if Nat.even m then LOd (S m) (seqL m) Fb1 else LE (seqL m) (FbStop m Fb1).
Definition nnL (m : nat) : nat :=
  if Nat.even m then (kOf (seqL m) - i0K (S m + 2) - 1)%nat else (kOf (seqL m) - i0K (S m + 2))%nat.
Definition specL (m : nat) (Fb1 : N) : option (lin3e50_sweep.rst * N) :=
  if Nat.even m then specO (S m) (seqL m) Fb1 else specE (seqL m) (FbStop m Fb1).
Lemma Fin_farS f : PinF f -> exists X, lin3e25_body.Fin X /\ farS f = mk6 *> [S0]^^0 *> X.
Proof.
  destruct f as [P|P q g|Pb g' P]; cbn [PinF farS]; intro H; [| |contradiction].
  - exists (XO P). split; [apply Fin_XO|reflexivity].
  - exists (XE P q g). split; [apply Fin_XE|reflexivity].
Qed.
Lemma DthAt_Er m Fb1 gd R : Nat.even m = false -> DthAt m Fb1 false gd R = DthE m Fb1 0 (S (kOf (seqL m))) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma DthAt_Or m Fb1 gd R : Nat.even m = true -> DthAt m Fb1 false gd R = DthO m Fb1 0 (kOf (seqL m)) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma DthAt_Ei m Fb1 gd R : Nat.even m = false -> DthAt m Fb1 true gd R = DthE m Fb1 1 (kOf (seqL m)) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma DthAt_Oi m Fb1 gd R : Nat.even m = true -> DthAt m Fb1 true gd R = DthO m Fb1 1 (kOf (seqL m) - 1) gd R.
Proof. unfold DthAt. intros ->. reflexivity. Qed.
Lemma evS_f n : Nat.even n = true -> Nat.even (S n) = false.
Proof. intro H. rewrite Nat.even_succ. unfold Nat.odd. rewrite H. reflexivity. Qed.
Lemma evS_t n : Nat.even n = false -> Nat.even (S n) = true.
Proof. intro H. rewrite Nat.even_succ. unfold Nat.odd. rewrite H. reflexivity. Qed.
End lin3e96_ind.
