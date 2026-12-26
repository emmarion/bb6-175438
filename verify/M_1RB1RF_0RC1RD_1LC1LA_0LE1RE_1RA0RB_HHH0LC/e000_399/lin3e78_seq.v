From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d31_death lin3m2_ahalf lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3d18_frame lin3d25_comp lin3d26_debris lin3d27_death lin3e22_chk lin3e23_seq lin3e25_body lin3e65_const lin3e65_lock lin3e69_seq lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e63_step lin3e72_ind lin3e72_join lin3e74_cyc lin3e74_c0 lin3e74_run lin3e74_seq lin3e76_stop lin3e76_gap lin3e76_res lin3e36_res lin3e29_chain lin3e16_res lin3e23_end lin3e71_step lin3e75_all lin3e78_old lin3e78_word lin3e78_real.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
