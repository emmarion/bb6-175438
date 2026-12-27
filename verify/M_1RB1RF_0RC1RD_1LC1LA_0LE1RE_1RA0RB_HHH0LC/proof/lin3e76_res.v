From L3 Require Import b2_to_d1_level2 c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb d0_to_e12_ret e19_to_e21_chk e22_to_e55_even e25_to_e74_c0
 e26_to_e485_digits e29_to_e67_alg e36_to_e78_old e55_to_e63_step e56_to_e57_ev e67_to_e72_word e72_to_e76_stop m1_to_m2_reent.
From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3e19_cert lin3e35_kap lin3e36_deb lin3e55_off.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3c2_coll lin3c2_phi lin3d24_leftend lin3d26_debris lin3e13_turn lin3e19_cert lin3e22_chk
 lin3e23_body lin3e23_seq lin3e25_body lin3e65_tp lin3e65_lock lin3e69_easy lin3e69_seq lin3e35_kap lin3e36_deb lin3e55_off.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require lin3e36_res.
Import lin3e56_memo lin3e63_step lin3e22_stop lin3e71_step lin3e74_cyc lin3e74_ctr lin3e55_chk lin3e69_stop lin3e76_num lin3e76_stop lin3e76_gap
 lin3e76_odd lin3e35_hcr lin3e36_res lin3e36_resK lin3e29_chain lin3e16_res lin3e21_res lin3e23_end.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Gen.
Variables (p : nat) (c : cst) (K : lev) (kap : nat) (gA0 gB0 NA NB : Z) (k0w jw j0 N1 : nat) (Fb0 : N).
Hypothesis Hp : (1 <= p)%nat.
Hypothesis HgA : (0 <= gA0)%Z.
Hypothesis HgB : (0 <= gB0)%Z.
Hypothesis HC : cstOK p c = true.
Hypothesis HK : kOK p K = true.
Hypothesis HW : winsB p k0w jw kap j0 = true.
Hypothesis Hk : (1 <= kap)%nat.
Hypothesis HP : (kap + 2 <= S p)%nat.
Hypothesis Hj : (2 * N1 + kap + 2 <= S p)%nat.
Hypothesis HB : lin3e23_seq.bodyB p c K kap gA0 gB0 NA NB 0 N1 Fb0 = true.
Notation gAn := (Z.to_nat gA0).
Notation gBn := (Z.to_nat gB0).
Notation RSx := (RS p gAn gBn (xqN kap) 0 Fb0).
Notation gapZ' := (gapZ p c K kap gA0 gB0 Fb0).
Variables (d G0 : N) (s n cc : nat).
Hypothesis HS : (S s + n <= N1)%nat.
Hypothesis Hgaps : forall k, (k < n)%nat -> Z.to_nat (gapZ' (k + S s)) = (cc + N.to_nat (gk d G0 k))%nat.
Hypothesis Hc : (cc <= Z.to_nat (gapZ' s))%nat.
Definition RoldS (R0 : side) : side := [S0]^^(Z.to_nat (gapZ' s) - cc) *> RSx R0 s.
Lemma RS_memRs R0 : forall k, (k <= n)%nat ->
  [S0]^^(N.to_nat (gk d G0 k)) *> RSx R0 (k + S s) =
  memR (2 * p + 3) cc (map (fun i => N.to_nat (gk d G0 i)) (rev (seq 0 (S k)))) (RoldS R0).
Proof using Hp HgA HgB HC HK HW Hk HP Hj HB HS Hgaps Hc.
  assert (EW : forall X, lin3m2_ahalf.WOv (2 * p + 4) *> X = D7 (Vpl (S (2 * p + 3))) X).
  { intro X. replace (2 * p + 4)%nat with (S (2 * p + 3)) by lia. rewrite lin3e13_turn.WOv_D7. reflexivity. }
  pose proof (RS_gap p c K kap gA0 gB0 NA NB k0w jw j0 N1 Fb0 Hp HgA HgB HC HK HW Hk HP Hj HB R0) as HRG.
  induction k as [|k IH]; intro Hk'.
  - cbn [seq rev app map memR Nat.add]. rewrite (HRG s ltac:(lia)), EW. unfold RoldS.
    replace (Z.to_nat (gapZ' s)) with (cc + (Z.to_nat (gapZ' s) - cc))%nat at 1 by lia.
    rewrite lpow_add, Str_app_assoc. reflexivity.
  - rewrite seq_S, rev_app_distr. cbn [rev app map memR Nat.add].
    replace (S (k + S s))%nat with (S (k + S s)) by lia.
    rewrite (HRG (k + S s)%nat ltac:(lia)), EW, (Hgaps k ltac:(lia)), lpow_add, Str_app_assoc.
    rewrite (IH ltac:(lia)). reflexivity.
Qed.
Variables (KAc : list nat) (k0s jw1s jws jps : nat).
Hypothesis HN : (S s + n + 1 = N1)%nat.
Hypothesis HgTop : Z.to_nat (gapZ' (n + S s)) = (cc + N.to_nat (gk d G0 n))%nat.
Hypothesis Haff : affL p c N1 (gA0 - cUA c) (gB0 - cUB c) = true.
Notation Gs := (Z.to_N (cUA c + zA p c gA0 gB0 N1)).
Notation Fbs := (FbQ p c K kap gA0 gB0 0 Fb0 N1).
Hypothesis HSt : stopB p k0s jw1s jws K Gs Fbs = true.
Hypothesis HPa : passB1 p jps K Gs Fbs = true.
Hypothesis Hdeb : debB (2 * p + 3) = true.
Hypothesis Hcc : cc = debc (2 * p + 3).
Definition LO : side :=
  ls (ls 0inf (lin3d26_debris.dstk (map (mA p gAn gBn) (seq 0 N1)) ++ KAc ++ lin3d24_leftend.KA)) (firstToks p K Gs Fbs).
Theorem odd_firstS R0 :
  SA p KAc gAn gBn N1 Fbs (RSx R0 N1) -[tm]->+
  cfgR LO 2 (enc (phiO (2 * p + 3) (2 * Lp (2 * p + 3) - 2)))
       (memR (2 * p + 3) cc (map (fun i => N.to_nat (gk d G0 i)) (rev (seq 0 (S n)))) (RoldS R0)).
Proof using All.
  eapply evstep_progress_trans; [exact (stop_ok p c gA0 gB0 KAc N1 _ _ Hp HgA HgB HC Haff)|].
  pose proof (RS_gap p c K kap gA0 gB0 NA NB k0w jw j0 N1 Fb0 Hp HgA HgB HC HK HW Hk HP Hj HB R0) as HRG.
  assert (ERS : RSx R0 N1 = lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gapZ' (n + S s))) *> RSx R0 (n + S s)).
  { rewrite <- (HRG (n + S s)%nat ltac:(lia)). f_equal. lia. }
  rewrite ERS, HgTop, lpow_add, Str_app_assoc, Hcc.
  rewrite <- (Z_N_nat (cUA c + zA p c gA0 gB0 N1)).
  rewrite (RS_memRs R0 n (le_n n)), Hcc. unfold LO.
  exact (stop_first p k0s jw1s jws jps K Gs Fbs _ _ Hp HSt HK HPa Hdeb).
Qed.
End Gen.
#[local] Set Default Proof Using "All".
Section EvenRes.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (2 <= m0)%nat.
Hypothesis He : Nat.even m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation M2 := (S (S (lp l))).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation G1 := (G1E (lp l) (lc l) (kOf l) (lgA l) (lgB l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation i0 := (i0K (m0 + 2)).
Local Notation nn := (kOf l - i0K (m0 + 2))%nat.
Local Notation Fbs Fb0 := (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l)).
Definition LE (Fb : N) : side :=
  ls (ls (LAZ p k gA gB KAc) [2; 3 + Z.to_nat (mRzF p (oe (oE l Fb)))]%nat)
     (toksF M2 p (G1F p (ost2 (oE l Fb))) (Fb2F p (ost3 (oE l Fb)))).
Definition RoldE (Fb0 : N) (R0 : side) : side := RoldS p c K (m0 + 2) gA gB Fb0 (i0 - 1) 4 R0.
Lemma memE jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Good m0 l 0 Fb0 ->
  [S0]^^(N.to_nat (GK ka k)) *> RS p gAn gBn (xqN (m0 + 2)) 0 Fb0 R0 k =
  memR (2 * p + 3) 4 (map (fun i => N.to_nat (GK ka (i0 + i))) (rev (seq 0 (S nn)))) (RoldE Fb0 R0).
Proof.
  intros HW HG. destruct HR as (_ & HN & HL & HNA). pose proof HN as (Hp & HgA & HgB & HC).
  destruct (fits_even m0 l Hm He HN HL) as (_ & I4 & IK & _).
  pose proof (k_le m0 l ltac:(lia) HN HL) as KL. pose proof (lev_pa m0 l ltac:(lia) HN HL) as Pa. pose proof (lev_am m0 l ltac:(lia) HN HL) as Am.
  assert (Hk3 : (3 <= ka)%nat) by lia.
  assert (Hgaps : forall k', (k' < nn)%nat ->
            Z.to_nat (gapZ p c K (m0 + 2) gA gB Fb0 (k' + S (i0 - 1))) = (4 + N.to_nat (gk (dK ka) (G0K ka) k'))%nat).
  { intros k' Hk'. unfold G0K. rewrite (gk_GK ka Hk3 i0 k').
    replace (k' + S (i0 - 1))%nat with (S (i0 - 1 + k')) by lia.
    rewrite (gap_nat m0 l ltac:(lia) HN HL Fb0 (i0 - 1 + k') ltac:(lia)). do 3 f_equal. lia. }
  assert (Hc : (4 <= Z.to_nat (gapZ p c K (m0 + 2) gA gB Fb0 (i0 - 1)))%nat).
  { replace (i0 - 1)%nat with (S (i0 - 2)) by lia. rewrite (gap_nat m0 l ltac:(lia) HN HL Fb0 (i0 - 2) ltac:(lia)). lia. }
  pose proof (RS_memRs p c K (m0 + 2) gA gB (lNA l) 0 (m0 + 5) jw j0 k Fb0 Hp HgA HgB HC (kOK_KfL p Hp) HW ltac:(clear - Hk3;lia) ltac:(clear - Hc I4 IK KL;lia) ltac:(clear - KL;lia)
                (body_real m0 l ltac:(clear - Hk3;lia) HN HL HNA Fb0 HG) (dK ka) (G0K ka) (i0 - 1) nn 4 ltac:(clear - Hc I4 IK;lia) Hgaps Hc R0 nn (le_n nn)) as X.
  unfold G0K in X. rewrite (gk_GK ka Hk3 i0 nn) in X.
  replace (nn + S (i0 - 1))%nat with k in X by lia. replace (i0 + nn)%nat with k in X by lia.
  unfold RoldE. rewrite X. f_equal. apply map_ext. intro i. rewrite (gk_GK ka Hk3 i0 i). reflexivity.
Qed.
Theorem even_first_real jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l 0 Fb0 ->
  SA p KAc gAn gBn 0 Fb0 R0 -[tm]->+
  cfgR (LE (Fbs Fb0)) 2 (enc (phiO (2 * p + 3) (2 * Lp (2 * p + 3) - 2)))
       (memR (2 * p + 3) 4 (map (fun i => N.to_nat (GK ka (i0 + i))) (rev (seq 0 (S nn)))) (RoldE Fb0 R0)).
Proof.
  intros HW HF HG. pose proof HR as (_ & HN & HL & _).
  pose proof (kOf_ge2 m0 l ltac:(lia) HN HL) as K2.
  pose proof (stop_even_ctr m0 l Hm He HR 0 ltac:(lia) jw j0 Fb0 R0 HW HF HG) as X. rewrite Nat.sub_0_r in X.
  pose proof (FbK_real m0 l Hm He HR 0 ltac:(lia) Fb0) as HFb. rewrite Nat.sub_0_r in HFb.
  unfold EvEndZ in X. destruct (deb3 m0 l Hm He HN HL) as [_ CC]. rewrite CC in X.
  change (og1 (oE l (Fbs Fb0))) with (gF M2 (p - 1) G1 (Fbs Fb0)) in X.
  rewrite (g1_law m0 l Hm He HN HL _ HFb) in X.
  replace (Z.to_nat (4 + Z.of_N (GK ka k)) - 4)%nat with (N.to_nat (GK ka k)) in X by lia.
  rewrite (memE jw j0 Fb0 R0 HW HG) in X. exact X.
Qed.
Theorem even_res_real jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l 0 Fb0 ->
  SA p KAc gAn gBn 0 Fb0 R0 -[tm]->+
  cfgR (resN (LE (Fbs Fb0)) (map (fun i => (nk (P0K ka) (dK ka) (G0K ka) i, Wk (P0K ka) (dK ka) (G0K ka) i)) (seq 0 (S nn))))
       2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2))) (RoldE Fb0 R0).
Proof.
  intros HW HF HG. pose proof HR as (_ & HN & HL & _).
  destruct (fits_even m0 l Hm He HN HL) as (FT & _).
  eapply progress_evstep_trans; [exact (even_first_real jw j0 Fb0 R0 HW HF HG)|].
  rewrite <- (P0K_real m0 l ltac:(lia) HN HL).
  exact (resv_loop_K ka nn ltac:(lia) FT (LE (Fbs Fb0)) (RoldE Fb0 R0)).
Qed.
End EvenRes.
#[local] Unset Default Proof Using.
#[local] Set Default Proof Using "All".
Section OddRes.
Variables (m0 : nat) (l : Lv).
Hypothesis Hm : (1 <= m0)%nat.
Hypothesis Ho : Nat.odd m0 = true.
Hypothesis HR : RealL m0 l.
Local Notation p := (lp l).
Local Notation c := (lc l).
Local Notation gA := (lgA l).
Local Notation gB := (lgB l).
Local Notation k := (kOf l).
Local Notation K := (KfL (lp l)).
Local Notation KAc := (map N.to_nat (lTkA l)).
Local Notation gAn := (Z.to_nat (lgA l)).
Local Notation gBn := (Z.to_nat (lgB l)).
Local Notation ka := (m0 + 2)%nat.
Local Notation i0 := (i0K (m0 + 2)).
Local Notation nn := (kOf l - i0K (m0 + 2) - 1)%nat.
Local Notation Fbs Fb0 := (FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb0 (kOf l)).
Local Notation Gs := (Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l))).
Definition LOd (Fb0 : N) : side := LO p c K (m0 + 2) gA gB k Fb0 KAc.
Definition RoldO (Fb0 : N) (R0 : side) : side := RoldS p c K (m0 + 2) gA gB Fb0 (i0 - 1) 4 R0.
Theorem odd_first_real jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l 0 Fb0 ->
  SA p KAc gAn gBn 0 Fb0 R0 -[tm]->+
  cfgR (LOd Fb0) 2 (enc (phiO (2 * p + 3) (2 * Lp (2 * p + 3) - 2)))
       (memR (2 * p + 3) 4 (map (fun i => N.to_nat (GK ka (i0 + i))) (rev (seq 0 (S nn)))) (RoldO Fb0 R0)).
Proof.
  intros HW HF HG. pose proof HR as (_ & HN & HL & HNA). pose proof HN as (Hp & HgA & HgB & HC).
  destruct (fits_odd m0 l Hm HN HL Ho) as (_ & I4 & IK).
  pose proof (k_le m0 l Hm HN HL) as KL. pose proof (lev_pa m0 l Hm HN HL) as Pa. pose proof (lev_am m0 l Hm HN HL) as Am.
  pose proof (kOf_ge2 m0 l Hm HN HL) as K2.
  assert (Hk3 : (3 <= ka)%nat) by lia.
  assert (Hgaps : forall k', (k' < nn)%nat ->
            Z.to_nat (gapZ p c K (m0 + 2) gA gB Fb0 (k' + S (i0 - 1))) = (4 + N.to_nat (gk (dK ka) (G0K ka) k'))%nat).
  { intros k' Hk'. unfold G0K. rewrite (gk_GK ka Hk3 i0 k').
    replace (k' + S (i0 - 1))%nat with (S (i0 - 1 + k')) by lia.
    rewrite (gap_nat m0 l Hm HN HL Fb0 (i0 - 1 + k') ltac:(lia)). do 3 f_equal. lia. }
  assert (HgTop : Z.to_nat (gapZ p c K (m0 + 2) gA gB Fb0 (nn + S (i0 - 1))) = (4 + N.to_nat (gk (dK ka) (G0K ka) nn))%nat).
  { unfold G0K. rewrite (gk_GK ka Hk3 i0 nn).
    replace (nn + S (i0 - 1))%nat with (S (i0 - 1 + nn)) by lia.
    rewrite (gap_nat m0 l Hm HN HL Fb0 (i0 - 1 + nn) ltac:(lia)). do 3 f_equal. lia. }
  assert (Hc : (4 <= Z.to_nat (gapZ p c K (m0 + 2) gA gB Fb0 (i0 - 1)))%nat).
  { replace (i0 - 1)%nat with (S (i0 - 2)) by lia. rewrite (gap_nat m0 l Hm HN HL Fb0 (i0 - 2) ltac:(lia)). lia. }
  destruct (FbK_val m0 l Hm HR 0 ltac:(lia) Fb0) as [EFb F41]. rewrite Nat.sub_0_r in EFb, F41.
  assert (EG : Gs = GsL p c gA gB (Nat.pred k)).
  { unfold GsL. replace (S (Nat.pred k)) with k by lia. reflexivity. }
  assert (HSt : stopB p (m0 + 5) (m0 + 5) (m0 + 6) K Gs (Fbs Fb0) = true).
  { rewrite EG. exact (stopB_odd m0 l Hm HN HL (Fbs Fb0) Ho F41). }
  assert (HPa : passB1 p (m0 + 5) K Gs (Fbs Fb0) = true).
  { rewrite EG. exact (passO m0 l Hm Ho HN HL (Fbs Fb0) EFb ltac:(lia)). }
  assert (Hdeb : debB (2 * p + 3) = true) by (rewrite <- (P0K_real m0 l Hm HN HL); exact (debB_K ka Hk3)).
  assert (Hcc : 4%nat = debc (2 * p + 3)) by (rewrite <- (P0K_real m0 l Hm HN HL); symmetry; exact (debc_K ka Hk3)).
  eapply evstep_progress_trans; [exact (counter_real m0 l Hm HR 0 ltac:(lia) jw j0 Fb0 R0 HW HF HG)|]. rewrite Nat.sub_0_r.
  pose proof (odd_firstS p c K (m0 + 2) gA gB (lNA l) 0 (m0 + 5) jw j0 k Fb0 Hp HgA HgB HC (kOK_KfL p Hp) HW ltac:(clear - Hk3;lia) ltac:(clear - Am Hc Hm Pa;lia) ltac:(clear - KL;lia)
                (body_real m0 l Hm HN HL HNA Fb0 HG) (dK ka) (G0K ka) (i0 - 1) nn 4 ltac:(clear - Hc HgTop I4 IK;lia) Hgaps Hc KAc (m0 + 5) (m0 + 5) (m0 + 6) (m0 + 5)
                ltac:(clear - Hc HgTop I4 IK;lia) HgTop (kStop_affL p c gA gB) HSt HPa Hdeb Hcc R0) as X.
  unfold LOd, RoldO.
  replace (map (fun i => N.to_nat (GK ka (i0 + i))) (rev (seq 0 (S nn)))) with (map (fun i => N.to_nat (gk (dK ka) (G0K ka) i)) (rev (seq 0 (S nn)))); [exact X|].
  apply map_ext. intro i. unfold G0K. rewrite (gk_GK ka Hk3 i0 i). reflexivity.
Qed.
Theorem odd_res_real jw j0 Fb0 R0 : winsB p (m0 + 5) jw (m0 + 2) j0 = true -> Fin R0 -> Good m0 l 0 Fb0 ->
  SA p KAc gAn gBn 0 Fb0 R0 -[tm]->+
  cfgR (resN (LOd Fb0) (map (fun i => (nk (P0K ka) (dK ka) (G0K ka) i, Wk (P0K ka) (dK ka) (G0K ka) i)) (seq 0 (S nn))))
       2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2))) (RoldO Fb0 R0).
Proof.
  intros HW HF HG. pose proof HR as (_ & HN & HL & _).
  destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _).
  eapply progress_evstep_trans; [exact (odd_first_real jw j0 Fb0 R0 HW HF HG)|].
  rewrite <- (P0K_real m0 l Hm HN HL).
  exact (resv_loop_K ka nn ltac:(lia) FT (LOd Fb0) (RoldO Fb0 R0)).
Qed.
End OddRes.
#[local] Unset Default Proof Using.
