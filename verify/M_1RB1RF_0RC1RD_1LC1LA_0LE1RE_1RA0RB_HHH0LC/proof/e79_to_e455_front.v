(* 16 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c1_to_e25_sim c1_to_z09_cross c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert
 d0_to_e12_ret d27_to_e65_tail d40_to_r20_jumpc e101_to_e121_lev e126_to_e402_gate e16_to_e16_chk e17_to_e19_step e19_to_e21_chk e22_to_e122_dig
 e22_to_e23_val2 e22_to_e55_even e23_to_e56_k5 e25_to_e74_c0 e26_to_e485_digits e27_to_xv8_fall e29_to_e67_alg e33_to_e115_p10 e36_to_e78_old
 e48_to_e88_norm e50_to_e87_run e51_to_e93_frz e52_to_e53_q3 e52_to_e57_e2 e55_to_e63_step e56_to_e57_ev e67_to_e72_word e72_to_e74_stk
 e72_to_e76_stop e74_to_e196_spill e74_to_e78_seq e74_to_e84_seq e77_to_perf_ta e78_to_e79_pop e82_to_e456_cap e83_to_e89_tokj e89_to_e701_range.
From L3 Require lin3e81_rec.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e79_eng.
Import lin3r_round lin3k_phi lin3b1_jump lin3d26_debris lin3d27_death lin3d31_child lin3e13_turn lin3e22_chk lin3e23_body lin3e23_seq lin3e65_lock
 lin3e35_kap lin3e56_memo lin3e63_step lin3e76_res lin3e35_hcr lin3e36_res lin3e29_chain lin3e16_res lin3e21_res lin3e78_old lin3e77_real lin3b2_rle
 lin3s3_ret lin3s14_ltape.
Local Open Scope Z_scope. Local Open Scope N_scope.
Fixpoint MdeathN (q : nat) (n : N) : list N :=
  match q with
  | O => []
  | S O => [3 + (3 * (2 * LpN 1 - 2) + n)]
  | S (S p as q') => (3 + (3 * (2 * LpN q - 2) + n)) :: MdeathN q' 2
  end.
Fixpoint dstkNN (Ms : list N) : list N := match Ms with [] => [] | m :: Ms' => dstkNN Ms' ++ [2; 3 + m] end.
Definition chunkRuns (ka i : nat) : list run :=
  stackN (map N.of_nat (lin3e13_turn.chK (Wk (P0K ka) (dK ka) (GK ka 0) i))) ++ [(S0, 2); (S1, lin3e77_real.nkN (P0K ka) (dK ka) (GK ka 0) i)].
Fixpoint chunksRuns (ka a cnt : nat) (L : list run) : list run :=
  match cnt with O => L | S c => chunkRuns ka a ++ chunksRuns ka (S a) c L end.
Definition firstRuns (p : nat) (K : lev) (G g : N) : list run :=
  match lin3k_phi.stk (dg (lin3e29_chain.wJs p K G g)) with
  | s :: K' => stackN (map N.of_nat (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]))) ++ [(S0, 2); (S1, Z.to_N (lin3e29_chain.cntZ p K G g))]
  | [] => []
  end.
Lemma MdeathN_ok q : forall n, map N.to_nat (MdeathN q n) = lin3d27_death.Mdeath q (N.to_nat n).
Proof.
  induction q as [|q IH]; intro n; [reflexivity|]. destruct q as [|p].
  - cbn [MdeathN lin3d27_death.Mdeath map]. f_equal. rewrite (LpN_eq 1). lia.
  - change (MdeathN (S (S p)) n) with ((3 + (3 * (2 * LpN (S (S p)) - 2) + n)) :: MdeathN (S p) 2).
    change (lin3d27_death.Mdeath (S (S p)) (N.to_nat n)) with ((3 + (3 * (2 * Lp (S (S p)) - 2) + N.to_nat n))%nat :: lin3d27_death.Mdeath (S p) 2).
    cbn [map]. rewrite (IH 2). f_equal. rewrite (LpN_eq (S (S p))). lia.
Qed.
Lemma dstkNN_ok Ms : map N.to_nat (dstkNN Ms) = lin3d26_debris.dstk (map N.to_nat Ms).
Proof.
  induction Ms as [|m Ms IH]; [reflexivity|]. cbn [dstkNN lin3d26_debris.dstk map]. rewrite map_app, IH. cbn [map]. do 3 f_equal. lia.
Qed.
Lemma map_to_of (X : list nat) : map N.to_nat (map N.of_nat X) = X.
Proof. induction X as [|x X IH]; [reflexivity|]. cbn [map]. rewrite Nat2N.id, IH. reflexivity. Qed.
Lemma base_den n L : den ((S0, 2) :: (S1, n) :: L) 0inf = lin3r_round.base (den L 0inf) (N.to_nat n).
Proof. reflexivity. Qed.
Lemma chunkRuns_den ka i L : den (chunkRuns ka i ++ L) 0inf = lin3e13_turn.resL (den L 0inf) (fst (chk ka i)) (snd (chk ka i)).
Proof.
  unfold chunkRuns. rewrite <- app_assoc, stackN_den, map_to_of. cbn [app]. rewrite base_den.
  unfold lin3e13_turn.resL, chk. cbn [fst snd]. do 2 f_equal. unfold nk, lin3e77_real.nkN. lia.
Qed.
Lemma chunksRuns_den ka cnt L : forall a, den (chunksRuns ka a cnt L) 0inf = resN (den L 0inf) (map (chk ka) (seq a cnt)).
Proof.
  induction cnt as [|c IH]; intro a; [reflexivity|]. cbn [chunksRuns seq map]. rewrite chunkRuns_den, IH.
  destruct (chk ka a) as [n W]. reflexivity.
Qed.
Lemma firstRuns_den p K G g L : den (firstRuns p K G g ++ L) 0inf = ls (den L 0inf) (lin3e29_chain.firstToks p K G g).
Proof.
  unfold firstRuns, lin3e29_chain.firstToks. destruct (lin3k_phi.stk (dg (lin3e29_chain.wJs p K G g))) as [|s K']; [reflexivity|].
  rewrite <- app_assoc, stackN_den, map_to_of. cbn [app]. rewrite base_den.
  rewrite Z_N_nat.
  replace (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]) ++ [0%nat; Z.to_nat (lin3e29_chain.cntZ p K G g)])
    with ((lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ K' ++ [3%nat]) ++ [0%nat; Z.to_nat (lin3e29_chain.cntZ p K G g)])
    by (rewrite <- !app_assoc; reflexivity).
  symmetry. rewrite lin3s3_ret.ls_app3. reflexivity.
Qed.
Import lin3e76_res.
Definition GsL (l : Lv) : N := Z.to_N (cUA (lc l) + zA (lp l) (lc l) (lgA l) (lgB l) (kOf l)).
Definition FbsL (m0 : nat) (l : Lv) (Fb : N) : N := FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 Fb (kOf l).
Definition LOruns (m0 : nat) (l : Lv) (Fb : N) (Dk : list N) : list run :=
  firstRuns (lp l) (KfL (lp l)) (GsL l) (FbsL m0 l Fb) ++ stackN Dk ++ stackN (lTkA l) ++ KAR.
Lemma LOruns_den m0 l Fb Dk :
  map N.to_nat Dk = lin3d26_debris.dstk (map (mA (lp l) (Z.to_nat (lgA l)) (Z.to_nat (lgB l))) (seq 0 (kOf l))) ->
  den (LOruns m0 l Fb Dk) 0inf = LOd m0 l Fb.
Proof.
  intro HD. unfold LOruns, LOd, LO. rewrite firstRuns_den. f_equal.
  rewrite stackN_den, stackN_den, KAR_den, <- !lin3s3_ret.ls_app3, HD, <- app_assoc. reflexivity.
Qed.
Definition deathL (ka cnt : nat) (L : list run) : list run := stackN (dstkNN (MdeathN (P0K ka) 2)) ++ chunksRuns ka 0 cnt L.
Lemma deathL_den ka cnt L :
  den (deathL ka cnt L) 0inf = ls (resN (den L 0inf) (map (chk ka) (seq 0 cnt))) (lin3d26_debris.dstk (lin3d27_death.Mdeath (P0K ka) 2)).
Proof. unfold deathL. rewrite stackN_den, dstkNN_ok, (MdeathN_ok (P0K ka) 2), chunksRuns_den. reflexivity. Qed.
Definition deathR (g : N) (X : list run) : list run := (S0, 8) :: (S1, 6) :: (S0, 1) :: (S1, 7) :: (S0, g) :: X.
Definition deathX (LL : list run) (g : N) (X : list run) : lscfg := (((C, LL, S1, deathR g X), []), []).
Lemma deathX_den LL g X :
  sdenL (deathX LL g X) = lin3w_wipe.CHr (den LL 0inf) [] (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^(N.to_nat g) *> den X 0inf).
Proof.
  unfold deathX, deathR. rewrite sdenL_eq. unfold lin3w_wipe.CHr.
  change (repeat Tp 7) with (repeat Tp 7 ++ []). rewrite rs_repP. cbn [ls rs lin3s14_ltape.matL lin3s11_tape.matI den].
  change (N.to_nat 8) with 8%nat. change (N.to_nat 6) with 6%nat. change (N.to_nat 1) with 1%nat. change (N.to_nat 7) with 7%nat.
  reflexivity.
Qed.
End lin3e79_eng.

Module lin3e79_x3.
Import lin3r_rules lin3d25_window lin3e22_chk lin3e65_lock lin3e35_kap lin3e56_memo lin3e72_ind lin3e74_c0 lin3e23_end lin3e78_seq lin3e76_res
 lin3s14_ltape lin3b2_rle lin3e63_step lin3e74_stk lin3e79_eng lin3e79_room lin3e25_far2.
Local Open Scope Z_scope. Local Open Scope N_scope.
Definition LOseq (n : nat) (Fb : N) : list run :=
  LOruns (S n) (seqL n) Fb (deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n))).
Lemma LOseq_den n Fb : den (LOseq n Fb) 0inf = LOd (S n) (seqL n) Fb.
Proof. apply LOruns_den. exact (deb_seq n). Qed.
Definition Fb1L (n : nat) : N :=
  Z.to_N (lin3e23_end.Fb1Z (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n))).
Definition gDeath (n : nat) (Fb0 : N) : N :=
  Z.to_N (gK (lp (seqL n)) (KfL (lp (seqL n))) (lin3e23_end.x0N (S n + 2)) Fb0 - 4 - lin3d25_window.UoN (P0K (S n + 2)) - lin3s6_kd.KdC (P0K (S n + 2))).
Definition xDeath (n : nat) (Fb0 : N) (X : list run) : lscfg :=
  deathX (deathL (S n + 2) (kOf (seqL n)) (LOseq n (Fb1L n))) (gDeath n Fb0) X.
Theorem start_xdeath_odd n Fb0 X : Nat.even n = true -> Good0 (S n) (seqL n) Fb0 -> (roomNeed n <= Z.of_N Fb0)%Z ->
  lin3e23_end.Start (lp (seqL n)) (map N.to_nat (lTkA (seqL n))) (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (KfL (lp (seqL n))) (S n + 2))) Fb0 (den X 0inf)
  -[tm]->+ sdenL (xDeath n Fb0 X).
Proof.
  intros He HG Hr.
  destruct (start_death_odd n Fb0 (den X 0inf) He (ex_intro _ X eq_refl) HG (room_all n Fb0 Hr)) as (g' & Eg & Run).
  unfold xDeath. rewrite deathX_den, deathL_den, LOseq_den.
  assert (E : N.to_nat (gDeath n Fb0) = g').
  { unfold gDeath. rewrite lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. lia. }
  rewrite E. exact Run.
Qed.
Definition x3 : lscfg := xDeath 0 lin3e23_val2.Fb00_e2 Xfar.
Theorem start_x3 :
  lin3e23_end.Start (lp (seqL 0)) (map N.to_nat (lTkA (seqL 0))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 0)) (KfL (lp (seqL 0))) (0 + 1 + 2))) lin3e23_val2.Fb00_e2 (den Xfar 0inf)
  -[tm]->+ sdenL x3.
Proof. exact (start_xdeath_odd 0 _ Xfar eq_refl (proj2 (roomB_ok 0 _ room3)) (proj1 (roomB_ok 0 _ room3))). Qed.
End lin3e79_x3.

Module lin3e81_le.
Import lin3r_rules lin3r_round lin3k_phi lin3d25_window lin3d26_debris lin3d31_child lin3e23_body lin3e23_seq lin3e25_body lin3e65_lock lin3e56_memo
 lin3e63_step lin3e72_ind lin3e74_c0 lin3e55_chk lin3e23_end lin3b2_rle lin3s3_ret lin3s11_tape lin3s14_ltape lin3e79_eng lin3e79_x3 lin3e76_res
 lin3e78_seq lin3e55_off lin3e76_stop lin3e79_room lin3e74_stk.
Local Open Scope Z_scope. Local Open Scope N_scope.
Definition firstRunsF (M q : nat) (G g : N) : list run :=
  match lin3k_phi.stk (dg (lin3e55_off.wJF M q G g)) with
  | s :: K' => stackN (map N.of_nat (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]))) ++ [(S0, 2); (S1, Z.to_N (lin3e55_off.cntF M q G g))]
  | [] => []
  end.
Lemma firstRunsF_den M q G g L : den (firstRunsF M q G g ++ L) 0inf = ls (den L 0inf) (lin3e55_off.toksF M q G g).
Proof.
  unfold firstRunsF, lin3e55_off.toksF. destruct (lin3k_phi.stk (dg (lin3e55_off.wJF M q G g))) as [|s K']; [reflexivity|].
  rewrite <- app_assoc, stackN_den, map_to_of. cbn [app]. rewrite base_den.
  rewrite Z_N_nat.
  replace (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]) ++ [0%nat; Z.to_nat (lin3e55_off.cntF M q G g)])
    with ((lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ K' ++ [3%nat]) ++ [0%nat; Z.to_nat (lin3e55_off.cntF M q G g)])
    by (rewrite <- !app_assoc; reflexivity).
  symmetry. rewrite lin3s3_ret.ls_app3. reflexivity.
Qed.
Definition LEruns (l : Lv) (Fb : N) (Dk : list N) : list run :=
  firstRunsF (S (S (lp l))) (lp l) (G1F (lp l) (ost2 (oE l Fb))) (Fb2F (lp l) (ost3 (oE l Fb)))
  ++ stackN [2; 3 + Z.to_N (mRzF (lp l) (oe (oE l Fb)))] ++ stackN Dk ++ stackN (lTkA l) ++ KAR.
Lemma LEruns_den l Fb Dk :
  map N.to_nat Dk = lin3d26_debris.dstk (map (mA (lp l) (Z.to_nat (lgA l)) (Z.to_nat (lgB l))) (seq 0 (kOf l))) ->
  den (LEruns l Fb Dk) 0inf = LE l Fb.
Proof.
  intro HD. unfold LEruns, LE, lin3e55_chk.LAZ. rewrite firstRunsF_den. f_equal.
  rewrite stackN_den. f_equal.
  - rewrite stackN_den, stackN_den, KAR_den, <- !lin3s3_ret.ls_app3, HD, <- app_assoc. reflexivity.
  - generalize (mRzF (lp l) (oe (oE l Fb))). intro z. cbn [map]. change (N.to_nat 2) with 2%nat. do 2 f_equal. lia.
Qed.
Definition deathXZ (LL : list run) (g : N) (X : list run) (Z : list titem) : lscfg := (((C, LL, S1, deathR g X), Z), []).
Lemma deathXZ_den LL g X Z :
  sdenL (deathXZ LL g X Z) = lin3w_wipe.CHr (den LL 0inf) [] (repeat Tp 7) (lin3d31_death.DdE *> [S0]^^(N.to_nat g) *> den X (den (matI Z) 0inf)).
Proof.
  unfold deathXZ, deathR. rewrite sdenL_eq. unfold lin3w_wipe.CHr.
  change (repeat Tp 7) with (repeat Tp 7 ++ []). rewrite rs_repP. generalize (den (matI Z) 0inf). intro r.
  cbn [ls rs lin3s14_ltape.matL den].
  change (N.to_nat 8) with 8%nat. change (N.to_nat 6) with 6%nat. change (N.to_nat 1) with 1%nat. change (N.to_nat 7) with 7%nat.
  generalize (den X r). intro v. generalize (N.to_nat g). intro gg. generalize (den LL 0inf). intro w. reflexivity.
Qed.
Definition FbsL1 (n : nat) : N :=
  FbQ (lp (seqL n)) (lc (seqL n)) (KfL (lp (seqL n))) (S n + 2) (lgA (seqL n)) (lgB (seqL n)) 0 (Fb1L n) (kOf (seqL n)).
Definition LEseq (n : nat) : list run :=
  LEruns (seqL n) (FbsL1 n) (deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n))).
Lemma LEseq_den n : den (LEseq n) 0inf = LE (seqL n) (FbsL1 n).
Proof. exact (LEruns_den (seqL n) (FbsL1 n) _ (deb_seq n)). Qed.
Definition xDeathE (n : nat) (Fb0 : N) (X : list run) (Z : list titem) : lscfg :=
  deathXZ (deathL (S n + 2) (S (kOf (seqL n))) (LEseq n)) (gDeath n Fb0) X Z.
Theorem start_xdeath_even n Fb0 X Z : Nat.odd n = true -> Good0 (S n) (seqL n) Fb0 -> (roomNeed n <= Z.of_N Fb0)%Z ->
  lin3e23_end.Start (lp (seqL n)) (map N.to_nat (lTkA (seqL n))) (Z.to_N (lin3e23_end.G0Z (lp (seqL n)) (KfL (lp (seqL n))) (S n + 2))) Fb0 (den X (den (matI Z) 0inf))
  -[tm]->+ sdenL (xDeathE n Fb0 X Z).
Proof.
  intros Ho HG Hr.
  assert (HF : Fin (den X (den (matI Z) 0inf))) by (exists (X ++ matI Z); rewrite lin3b2_sim.den_app; reflexivity).
  destruct (start_death_even n Fb0 _ Ho HF HG (room_all n Fb0 Hr)) as (g' & Eg & Run).
  unfold xDeathE. rewrite deathXZ_den, deathL_den, LEseq_den.
  assert (E : N.to_nat (gDeath n Fb0) = g').
  { unfold gDeath. rewrite lin3d25_window.UoN_eq, lin3s6_kd.KdC_eq, lin3m2_rcfg.KdF_eq. lia. }
  rewrite E. exact Run.
Qed.
End lin3e81_le.

Module lin3e81_inst.
Import lin3r_rules lin3e65_lock lin3e56_memo lin3e23_end lin3e23_val3 lin3b2_rle lin3s11_tape lin3s14_ltape lin3e79_room lin3e72_ind lin3e81_le
 lin3e74_rec lin3e63_step.
Local Open Scope Z_scope. Local Open Scope N_scope.
Lemma setM_lp l a b : lp (setM l a b) = lp l.       Proof. reflexivity. Qed.
Lemma setM_lTkA l a b : lTkA (setM l a b) = lTkA l. Proof. reflexivity. Qed.
Lemma setM_kOf l a b : kOf (setM l a b) = kOf l.    Proof. reflexivity. Qed.
Definition x4 (X : list run) (Z : list titem) : lscfg := xDeathE 1 lin3e23_val3.Fb00_e3 X Z.
Theorem start_x4 X Z :
  lin3e23_end.Start (lp (seqL 1)) (map N.to_nat (lTkA (seqL 1))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 1)) (KfL (lp (seqL 1))) (1 + 1 + 2)))
     lin3e23_val3.Fb00_e3 (den X (den (matI Z) 0inf))
  -[tm]->+ sdenL (x4 X Z).
Proof. exact (start_xdeath_even 1 _ X Z eq_refl (proj2 (roomB_ok 1 _ room4)) (proj1 (roomB_ok 1 _ room4))). Qed.
End lin3e81_inst.

Module lin3e124_cnt.
Import Znumtheory Zpow_facts lin3e63_step lin3e72_ind lin3e71_step lin3e72_join lin3e69_stop lin3e69_seq.
Local Open Scope Z_scope.
Lemma kOf_o m l : RealL (S m) l -> Nat.odd (S m) = true ->
  3 * (2 * Z.of_nat (lin3e63_step.kOf l) + Z.of_nat (S m) + 3 - 12) = 46 * (4 ^ Z.of_nat (S (S m)) - 1).
Proof.
  intros HR Ho. pose proof HR as (_ & HN & HL & _). assert (Hm : (1 <= S m)%nat) by lia.
  destruct (kOf_par (S m) l Hm HN HL) as [Kp _]. specialize (Kp Ho).
  pose proof (lev_pa (S m) l Hm HN HL) as Pa. pose proof (lev_a4 (S m) l Hm HN HL) as A4. lia.
Qed.
Lemma kOf_l2 : Z.of_nat (lin3e63_step.kOf (seqL 2)) = 1958.
Proof. pose proof (kOf_o 2 _ (memo_seq_closed 2) eq_refl) as H. change (4 ^ Z.of_nat 4) with 256 in H. lia. Qed.
End lin3e124_cnt.

Module lin3e84_i2.
Import lin3r_rules lin3r_round lin3d24_leftend lin3d38_level0 lin3c3_marker lin3e22_val3 lin3e23_body lin3e23_end lin3e23_val3 lin3e25_body
 lin3e25_val3 lin3e50_sweep lin3e52_odd lin3e52_e2 lin3e53_link lin3e57_fun lin3e57_d2 lin3e57_e2 lin3e56_memo lin3e65_lock lin3e72_ind lin3e74_rec
 lin3e74_run lin3e84_seq.
Module M := lin3e25_memo3.
Lemma K2_eq : pinchK 0 = e2_K.
Proof. rewrite (pinchK_odd 0 eq_refl), seq0_eq. apply lN_eqb_true. vm_cast_no_check (eq_refl true). Qed.
Lemma cF2_eq : cFS 0 = Z.of_N h2_cF.
Proof. rewrite (cFS_odd 0 eq_refl), seq0_eq. apply Z.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Lemma TkA2_eq : lTkA (seqL 1) = M.TkA.
Proof. destruct seq1_fields as (_ & _ & _ & _ & _ & E & _). rewrite E. reflexivity. Qed.
Lemma lp2_eq : lp (seqL 1) = 978%nat.
Proof. destruct seq1_fields as (E & _). rewrite E. reflexivity. Qed.
Lemma G2_eq : Z.to_N (G0Z (lp (seqL 1)) (KfL (lp (seqL 1))) (2 + 2)) = G0e.
Proof. rewrite (G0_seq 1), lp2_eq. apply N.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Theorem pinch84_e2 (a : N) Y : (h2_cF <= a)%N -> Fin Y ->
  Barr0 (retS (map N.to_nat e2_K) ([S0]^^(N.to_nat a) *> mk6 *> Y)) -[tm]->+ Start 978 M.KAc_E G0e (a - h2_cF) (mk6 *> Y).
Proof.
  intros Ha HY. pose proof (pinch_seq 0 a 0 Y ltac:(rewrite cF2_eq; lia) HY) as R.
  rewrite K2_eq, TkA2_eq, G2_eq, lp2_eq, cF2_eq in R.
  replace (Z.to_N (Z.of_N a - Z.of_N h2_cF)) with (a - h2_cF)%N in R by lia.
  exact R.
Qed.
Local Open Scope N_scope.
Theorem freeO_start84 st P m0 : freeO st e2_K = Some (P, m0) -> h2_cF + 2 <= m0 ->
  rden st (ls 0inf (map N.to_nat e2_K ++ KA)) 0inf -[tm]->+ Start 978 M.KAc_E G0e (m0 - 2 - h2_cF) (FtrO P).
Proof.
  intros HF Hm. eapply progress_trans; [exact (freeO_ok st e2_K P m0 HF)|].
  rewrite toksO_split by lia.
  apply (pinch84_e2 (m0 - 2) (retS (map N.to_nat (lin3s3_vdesc.vKN 1 (P - 2))) (rs (tl0 WdV) 0inf))); [lia|].
  apply Fin_retS. apply Fin_rs.
Qed.
Theorem e2_start84 :
  rden e2_st (ls 0inf (map N.to_nat e2_K ++ KA)) 0inf -[tm]->+
  Start 978 KAc_e3 (Z.to_N (G0Z 978 K_e3 4)) Fb00_e3 (FtrO 63084).
Proof.
  pose proof (freeO_start84 e2_st 63084%nat e2_m0 e2_chk e2_gap57) as R.
  rewrite e2_fb57 in R. rewrite g0_e3. exact R.
Qed.
End lin3e84_i2.

Module lin3e81_i4.
Import lin3r_rules lin3r_round lin3d24_leftend lin3e23_body lin3e65_lock lin3e56_memo lin3e23_end lin3e23_val3 lin3e25_val3 lin3e22_val3 lin3e50_sweep
 lin3b2_rle lin3s11_tape lin3s14_ltape lin3b1_jump lin3e0_fastphi lin3e72_ind lin3e74_rec lin3e81_inst.
Local Open Scope Z_scope. Local Open Scope N_scope.
Definition far4X : list run := [(S1, 6)].
Definition far4Z : list titem := [TReg 63083 63082; TRun (S0, 30); TRun (S1, 6); TRun (S0, 6); TRun (S1, 3); TRun (S0, 1); TRun (S1, 6)].
Lemma retS_vKN k : forall p v,
  lin3e23_body.retS (map N.to_nat (lin3s3_vdesc.vKN p k)) v = trainS (p + k) k v.
Proof.
  induction k as [|k IH]; intros p v.
  - reflexivity.
  - rewrite lin3s3_vdesc.vKN_snoc, map_app, lin3e23_body.retS_app, IH. cbn [map lin3e23_body.retS].
    replace (p + S k)%nat with (S (p + k)) by lia. cbn [trainS Nat.pred].
    replace (N.to_nat 2 - 2)%nat with 0%nat by reflexivity.
    replace (N.to_nat (6 * lin3e0_fastphi.LpF (S (p + k)) + 2) - 2)%nat with (N.to_nat (6 * LpN (S (p + k)))) by (rewrite lin3e0_fastphi.LpF_eq; lia).
    reflexivity.
Qed.
Lemma WdV_runs : rs (tl0 lin3e52_odd.WdV) 0inf = den [(S0, 30); (S1, 6); (S0, 6); (S1, 3); (S0, 1); (S1, 6)]%N 0inf.
Proof. vm_compute. reflexivity. Qed.
Theorem far4_den : lin3e53_link.FtrO 63084 = den far4X (den (matI far4Z) 0inf).
Proof.
  unfold lin3e53_link.FtrO, far4X, far4Z. change (63084 - 2)%nat with 63082%nat.
  rewrite (retS_vKN 63082 1). change (1 + 63082)%nat with 63083%nat. rewrite WdV_runs.
  cbn [matI]. rewrite lin3b2_sim.den_app, regRuns_den. reflexivity.
Qed.
Lemma start4_form R :
  lin3e23_end.Start (lp (seqL 1)) (map N.to_nat (lTkA (seqL 1))) (Z.to_N (lin3e23_end.G0Z (lp (seqL 1)) (KfL (lp (seqL 1))) (1 + 1 + 2))) lin3e23_val3.Fb00_e3 R =
  lin3e23_end.Start 978 KAc_e3 (Z.to_N (lin3e23_end.G0Z 978 K_e3 4)) lin3e23_val3.Fb00_e3 R.
Proof.
  rewrite seq1_eq, !setM_lp, setM_lTkA.
  destruct lin3e76_inst.f4 as (E1 & _ & _ & _ & E5). rewrite E5, E1, lin3e76_inst.K4. reflexivity.
Qed.
Theorem e2_x4 :
  rden lin3e52_e2.e2_st (ls 0inf (map N.to_nat lin3e52_e2.e2_K ++ lin3d24_leftend.KA)) 0inf -[tm]->+ sdenL (x4 far4X far4Z).
Proof.
  eapply progress_trans; [exact lin3e84_i2.e2_start84|]. rewrite far4_den, <- start4_form. exact (start_x4 far4X far4Z).
Qed.
End lin3e81_i4.

Module lin3e81_gen.
Import lin3d25_window lin3e22_chk lin3e23_seq lin3e65_lock lin3e35_kap lin3e56_memo lin3e23_end lin3b2_rle lin3s11_tape lin3s14_ltape lin3e79_eng
 lin3e79_x3 lin3e72_ind lin3e81_le lin3e63_step.
Local Open Scope Z_scope. Local Open Scope N_scope.
Definition Fb1G (m0 : nat) (l : Lv) : N := Z.to_N (lin3e23_end.Fb1Z (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l)).
Definition gDeathG (m0 : nat) (l : Lv) (Fb0 : N) : N :=
  Z.to_N (gK (lp l) (KfL (lp l)) (lin3e23_end.x0N (m0 + 2)) Fb0 - 4 - lin3d25_window.UoN (P0K (m0 + 2)) - lin3s6_kd.KdC (P0K (m0 + 2))).
Definition debG (l : Lv) : list N := deb (lp l) (lc l) (lgA l) (lgB l) (kOf l).
Definition FbsG (m0 : nat) (l : Lv) : N := FbQ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) 0 (Fb1G m0 l) (kOf l).
Definition LEseqG (m0 : nat) (l : Lv) : list run := LEruns l (FbsG m0 l) (debG l).
Definition xDeathEG (m0 : nat) (l : Lv) (Fb0 : N) (X : list run) (Z : list titem) : lscfg :=
  deathXZ (deathL (m0 + 2) (S (kOf l)) (LEseqG m0 l)) (gDeathG m0 l Fb0) X Z.
Lemma LEseqG_eq n : LEseqG (S n) (seqL n) = LEseq n.
Proof. unfold LEseqG, LEseq, FbsG, FbsL1, Fb1G, Fb1L, debG. reflexivity. Qed.
Lemma gDeathG_eq n Fb0 : gDeathG (S n) (seqL n) Fb0 = gDeath n Fb0.
Proof. unfold gDeathG, gDeath. reflexivity. Qed.
Lemma xDeathEG_eq n Fb0 X Z : xDeathEG (S n) (seqL n) Fb0 X Z = xDeathE n Fb0 X Z.
Proof. unfold xDeathEG, xDeathE. rewrite LEseqG_eq, gDeathG_eq. reflexivity. Qed.
End lin3e81_gen.

Module lin3z04_start4.
Import lin3k_phi lin3d31_child lin3s7_blk lin3e35_kap lin3e56_memo lin3e55_chk lin3e23_val3 lin3b2_rle lin3s3_ret lin3s11_tape lin3s14_ltape
 lin3b1_jump lin3e0_fastphi lin3e21_res lin3e79_eng lin3e55_off lin3e76_stop lin3e81_le lin3e81_gen lin3e81_rec lin3e81_inst lin3e63_step lin3e19_land
 lin3e19_can lin3e21_pass lin3e35_hcr lin3e36_res lin3e13_turn.
Local Open Scope Z_scope. Local Open Scope N_scope.
Fixpoint valH (w : list ps) : N * N := match w with [] => (0, 1) | x :: v => let '(a, m) := valH v in (offp x m + a, 4 * m + 1) end.
Lemma LpN_S p : LpN (S p) = 4 * LpN p + 1.
Proof. rewrite <- !lin3e0_fastphi.LpF_eq. unfold lin3e0_fastphi.LpF. reflexivity. Qed.
Lemma valH_eq w : valH w = (valW w, LpN (length w)).
Proof. induction w as [|x v IH]; [reflexivity|]. cbn [valH valW length]. rewrite IH, LpN_S. reflexivity. Qed.
Definition chunkL (P : nat) (C s g : N) : list run :=
  let Y := C - g in
  let w := lin3c7_cross.lowWL Y P in
  let h := hOf P Y in
  stackN (map N.of_nat (chK (chW (N.to_nat h) w))) ++ [(S0, 2); (S1, (3 + (3 * (s - (fst (valH w) + offO P h)) + 2))%N)].
Fixpoint chunksL (P : nat) (C s d g : N) (cnt : nat) (L : list run) : list run :=
  match cnt with O => L | S c => chunkL P C s g ++ chunksL P C s d (16 * g + d) c L end.
Lemma chunksL_eq ka cnt L : forall a,
  chunksL (P0K ka) (Cn (P0K ka)) (s0N (P0K ka)) (dK ka) (lin3e21_res.gk (dK ka) (GK ka 0) a) cnt L = chunksRuns ka a cnt L.
Proof.
  induction cnt as [|c IH]; intro a; [reflexivity|]. cbn [chunksL chunksRuns].
  change (16 * lin3e21_res.gk (dK ka) (GK ka 0) a + dK ka) with (lin3e21_res.gk (dK ka) (GK ka 0) (S a)). rewrite IH. f_equal.
  unfold chunkL, chunkRuns. cbv zeta. rewrite lin3c7_cross.lowWL_eq, valH_eq. reflexivity.
Qed.
Definition firstRunsL (M q : nat) (G g : N) : list run :=
  let w := lin3c7_cross.lowWL (Z.to_N (lin3e55_off.YF M q G g)) (M + q + 3) in
  match lin3k_phi.stk (dg w) with
  | s :: K' =>
    let t := lin3e55_off.tailF M q G in
    stackN (map N.of_nat (lin3c9_glue.c7toks (lin3d31_child.keyE 0) s ++ (K' ++ [3%nat]))) ++
    [(S0, 2); (S1, Z.to_N (lin3e55_off.tS t + (Z.of_N (lin3e55_off.tG t) + 4 + lin3e55_off.qKz (lin3e55_off.tq t - 1)) + Z.of_N g + 6 - Z.of_N (lin3s7_blk.cellsW w))%Z)]
  | [] => []
  end.
Lemma firstRunsL_eq M q G g : firstRunsL M q G g = firstRunsF M q G g.
Proof. unfold firstRunsL, firstRunsF, lin3e55_off.cntF, lin3e55_off.wJF. cbv zeta. rewrite lin3c7_cross.lowWL_eq. exact eq_refl. Qed.
Definition LErunsL (l : Lv) (Fb : N) (Dk : list N) : list run :=
  let o := oE l Fb in
  firstRunsL (S (S (lp l))) (lp l) (G1F (lp l) (ost2 o)) (Fb2F (lp l) (ost3 o))
  ++ stackN [2; 3 + Z.to_N (mRzF (lp l) (oe o))] ++ stackN Dk ++ stackN (lTkA l) ++ KAR.
Lemma LErunsL_eq l Fb Dk : LErunsL l Fb Dk = LEruns l Fb Dk.
Proof. unfold LErunsL, LEruns. cbv zeta. rewrite firstRunsL_eq. exact eq_refl. Qed.
Lemma deathXZ_ext L1 L2 g1 g2 X Z : L1 = L2 -> g1 = g2 -> deathXZ L1 g1 X Z = deathXZ L2 g2 X Z.
Proof. intros -> ->. reflexivity. Qed.
Definition x4F (X : list run) (Z : list titem) : lscfg :=
  let P := P0K 4 in
  deathXZ (stackN (dstkNN (MdeathN P 2)) ++ chunksL P (Cn P) (s0N P) (dK 4) (GK 4 0) (S (kOf lv4c)) (LErunsL lv4c (FbsG 2 lv4c) (debG lv4c)))
          (gDeathG 2 lv4c lin3e23_val3.Fb00_e3) X Z.
Theorem x4F_eq X Z : x4F X Z = x4 X Z.
Proof.
  unfold x4. rewrite <- xDeathEG_eq.
  transitivity (xDeathEG 2 lv4c lin3e23_val3.Fb00_e3 X Z); [|rewrite lv4c_eq; exact (eq_refl _)].
  unfold x4F, xDeathEG, deathL. cbv zeta. apply deathXZ_ext; [|exact (eq_refl _)].
  apply (f_equal (app (stackN (dstkNN (MdeathN (P0K 4) 2))))).
  refine (eq_trans (chunksL_eq 4 (S (kOf lv4c)) _ 0) _).
  apply (f_equal (chunksRuns 4 0 (S (kOf lv4c)))).
  exact (LErunsL_eq lv4c (FbsG 2 lv4c) (debG lv4c)).
Qed.
End lin3z04_start4.

Module lin3z06_k5.
Local Open Scope nat_scope.
Lemma c5 : lin3e63_step.kOf (lin3e72_ind.seqL 2) = 1958%nat.
Proof. pose proof lin3e124_cnt.kOf_l2 as H. lia. Qed.
Lemma k5v : lin3e63_step.kOf lin3e56_k5.lv5 = 1958%nat.
Proof. rewrite <-(lin3e81_inst.setM_kOf lin3e56_k5.lv5 0 0),<-lin3e74_rec.seq2_eq. exact c5. Qed.
End lin3z06_k5.

Module lin3e451_pairs.
Import lin3e26_step lin3e35_kap lin3e36_res lin3e36_resK lin3e30_gen lin3e78_old lin3e79_pop lin3e16_res lin3e35_hcr.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition residual ka a r l :=
 resN l (map (lin3e78_old.chk ka) (seq (i0K ka+a) r)).
Lemma pair_suffix ka l k a r : 3<=ka ->
 resN l (map (lin3e78_old.chk ka) (seq (i0K ka+a) (2*k+r)))=
 resS26 (residual ka (a+2*k) r l) (chks (P0K ka) (dK ka) (G0K ka) a k).
Proof.
 intro H. revert a. induction k as [|k IH];intro a.
 - replace (a+2*0) with a by lia. reflexivity.
 - replace (2*S k+r) with (S (S (2*k+r))) by lia.
   cbn [seq map]. rewrite (proj1 (lin3e79_pop.chk_shift ka a H)).
   replace (S (i0K ka+a)) with (i0K ka+S a) by lia.
   rewrite (proj1 (lin3e79_pop.chk_shift ka (S a) H)).
   replace (S (i0K ka+S a)) with (i0K ka+S (S a)) by lia.
   cbn [resN chks chk6 resS26]. rewrite IH.
   replace (a+2*S k) with (S (S a)+2*k) by lia. reflexivity.
Qed.
End lin3e451_pairs.

Module lin3e401_far.
Import lin3r_round lin3b1_jump lin3c3_marker lin3d25_train lin3s11_tape lin3e51_wake lin3e126_dv lin3e81_i4 lin3e91_sweep lin3e96_ind.
Local Open Scope nat_scope.
Lemma finish_train k :
 mk6 *> lin3s11_tape.trainS (1+k) k (rs (tl0 lin3e52_odd.WdV) 0inf) =
 trainR (dts (2+k)) (Dv *> 0inf).
Proof.
 induction k as [|k IH].
 - vm_compute. reflexivity.
 - rewrite !Nat.add_succ_r.
   cbn [lin3s11_tape.trainS Nat.pred dts trainR].
   rewrite LpN_eq,N2Nat.inj_mul,Nat2N.id.
   change (N.to_nat 6) with 6. rewrite <-IH. reflexivity.
Qed.
Theorem far_odd_train P : 2<=P ->
 farS (FarO P)=trainR (dts P) (Dv *> 0inf).
Proof.
 intros H. cbn [farS]. unfold lin3e91_sweep.XO.
 rewrite lin3e81_i4.retS_vKN.
 pose proof (finish_train (P-2)) as E.
 replace (2+(P-2)) with P in E by lia. exact E.
Qed.
End lin3e401_far.

Module lin3e452_debt.
Import lin3e83_law Znumtheory Zpow_facts lin3e37_lean lin3e92_inv lin3e19_cert lin3e35_kap lin3e36_deb lin3e35_hcr lin3e36_res lin3e21_res lin3e9_unit
 lin3e16_turn lin3e94_trunc lin3e94_reg.
Local Open Scope Z_scope.
Section EndPair.
Variable ka : nat.
Hypothesis K : (3<=ka)%nat.
Notation P0 := (P0K ka).
Notation P := (PK ka).
Notation kc := (lin3e36_res.kcK ka).
Notation c1 := (c1Z P0 (dK ka) kc).
Notation kp := (kpZ P0 kc).
Lemma short_bill i xm x0 :
 expOK i 2 -> x0=256*xm+17*c1 ->
 30*remT ka i 2=R30 P0 c1 kp kc (debc P0) xm ->
 tokJ ka (i+2) 2<=14 ->
 exists g, R30 P0 c1 kp kc (debc P0) x0=30*(UKKv ka+Z.of_nat g) /\
           3*Z.of_nat g=14-tokJ ka (i+2) 2.
Proof.
 intros E X H T.
 pose proof (hcr_K ka K kc (debc_K ka K)) as C.
 pose proof (remT_f ka K i 2 (le_n 2) E) as F.
 pose proof (tok_div3 ka K (i+2) 2 (le_n 2) ltac:(unfold expOK in *;lia)) as B.
 pose proof (K14 ka K) as L.
 assert (A:R30 P0 c1 kp kc (debc P0) x0=30*remT ka (i+2) 2).
 { rewrite R30_aff,X. rewrite R30_aff in H. lia. }
 change (KR P+6-3*UKKv ka=14) in L.
 exists (Z.to_nat (remT ka (i+2) 2-UKKv ka)). lia.
Qed.
End EndPair.
End lin3e452_debt.

Module lin3e452_place.
Import lin3e83_law lin3e26_step lin3e30_gen Znumtheory Zpow_facts lin3e92_inv lin3r_rules lin3r_round lin3b2_rle lin3e19_cert lin3e35_kap lin3e35_hcr
 lin3e36_res lin3e36_resK lin3e21_res lin3e9_inv lin3e137_emp lin3e16_turn lin3e94_trunc lin3e33_trunc lin3e94_reg lin3e452_exit lin3e452_debt
 lin3e451_pairs.
Local Open Scope Z_scope.
Section EndPair.
Variable ka : nat.
Hypothesis K : (3<=ka)%nat.
Notation P0 := (P0K ka).
Notation kc := (lin3e36_res.kcK ka).
Notation c1 := (c1Z P0 (dK ka) kc).
Notation kp := (kpZ P0 kc).
Notation atR a := (Z.of_nat (rk P0 (dK ka) (G0K ka) a)).
Definition remaining_side i t Gx R :=
 trailR (map (fun r => (fB P0 r - 2)%N) (rzT ka i t))
    ([S1]^^6 *> [S0]^^(N.to_nat Gx) *> den R 0inf).
Definition OneLeft a t Gx R l dst :=
 let i:=(i0K ka+(a-2))%nat in
 exists X g,(2<=X)%N /\ 30*(Z.of_N X-6)=L30 P0 c1 kp kc (atR a) /\
 3*Z.of_nat g=14-tokJ ka (i+2) 2 /\
 dst=plain_return ka l X g (remaining_side i t Gx R).
Theorem zero_pair nn a t Gx R l c :
 fitsK ka nn -> (4<=a)%nat -> (a+1<=nn)%nat ->
 let i:=(i0K ka+(a-2))%nat in
 expOK i 2 -> tokJ ka (i+2) 2<=14 ->
 TrS ka a t Gx [] R (residual ka a 2 l) c ->
 exists dst,c -[tm]->+ dst /\ OneLeft a t Gx R l dst.
Proof.
 intros F A B i E T Start.
 destruct (trs_chr_any ka a t Gx [] R _ c K Start) as (X0 & top & r0 & H & L & Eq & U & Y).
 fold i in Y. change (rs (tl0 (lin3w_episodes.fw top [Tp])) r0=
     [S0]^^(N.to_nat (X0-2)) *> remaining_side i t Gx R) in Y.
 pose proof (ResOK_K ka nn K F 1 a A ltac:(lia)) as Res.
 pose proof Res as (_ & _ & _ & _ & Prev & _).
 assert (Head:30*remT ka i 2=R30 P0 c1 kp kc (debc P0) (atR (a-4)%nat)).
 { unfold TrS,InvS in Start. destruct Start as (_ & _ & _ & N & _ & HD & _).
   unfold rzT in *. destruct t;[contradiction|]. exact HD. }
 destruct (short_bill ka K i _ _ E Prev Head T) as (g & D & G).
 assert (Split:residual ka a 2 l=resS26 l (chks P0 (dK ka) (G0K ka) a 1)).
 { pose proof (pair_suffix ka l 1 a 0 K) as Q. exact Q. }
 rewrite Split in Eq. cbn [chks resS26 chk6] in Eq,Res.
 destruct (direct_place ka K _ _ _ _ _ _ _ _ l _ _ X0 top r0 _ g Res H L D U Y)
    as (X & J & LL & Run).
 rewrite Eq. eexists. split;[exact Run|].
 exists X,g. exact (conj J (conj LL (conj G eq_refl))).
Qed.
End EndPair.
End lin3e452_place.

Module lin3e453_join.
Import lin3e83_law Znumtheory Zpow_facts lin3e92_inv lin3r_rules lin3e36_res lin3e96_ind lin3e137_cnt lin3e137_end lin3e94_trunc lin3e452_place
 lin3e453_pinch lin3e453_spec lin3e451_pairs lin3e108_l1s.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition TailZero m Fb a t Gx R dst :=
 let ka:=S m+2 in let i:=i0K ka+(a-2) in
 exists g,(3*Z.of_nat g=14-tokJ ka (i+2) 2)%Z /\
 dst=empty_pinch m Fb (last_side ka g (remaining_side ka i t Gx R)).
Theorem one_to_pinch m Fb a t Gx R c :
 a=nnL m-1 ->
 OneLeft (S m+2) a t Gx R (Lres m Fb) c ->
 exists dst, c -[tm]->+ dst /\ TailZero m Fb a t Gx R dst.
Proof.
 intros E (X & g & H & EL & D & ->).
 rewrite E in EL.
 eexists. split;[exact (proj2 (pinch_one m Fb X g _ H EL))|].
 exists g. exact (conj D eq_refl).
Qed.
Theorem zero_to_pinch m Fb a t Gx R c :
 let ka:=S m+2 in let i:=i0K ka+(a-2) in
 4<=a -> a+1=nnL m -> expOK i 2 -> (tokJ ka (i+2) 2<=14)%Z ->
 TrS ka a t Gx [] R (residual ka a 2 (Lres m Fb)) c ->
 exists dst, c -[tm]->+ dst /\ TailZero m Fb a t Gx R dst.
Proof.
 intros ka i A B E T S.
 destruct (zero_pair ka ltac:(unfold ka;lia) (nnL m) a t Gx R (Lres m Fb) c
   (proj1 (fitsL m)) A ltac:(lia) E T S) as (mid & P & End).
 destruct (one_to_pinch m Fb a t Gx R mid ltac:(lia) End) as (dst & J & Out).
 exists dst. exact (conj (progress_trans _ _ _ _ P J) Out).
Qed.
Local Opaque kL nnL.
End lin3e453_join.

Module lin3e455_front.
Import lin3r_round lin3k_phi lin3e51_sweepv lin3e84_seq lin3e36_res lin3d24_leftend lin3c3_marker lin3e25_body lin3e112_join lin3e140_dth lin3e140_gap
 lin3e196_root lin3e196_contact lin3d25_train lin3e196_train lin3e453_pinch lin3e453_spec lin3e453_join lin3e452_place lin3e93_sweep.
Local Open Scope Z_scope.
Definition behind_gap m b r :=
 [S0]^^(6*Lp (qS m-1)) *> trainR (lin3e51_wake.dts (qS m-1))
  (lin3e50_btrain.Db *> [S0]^^(Z.to_nat (gd2L m b)) *> r).
Lemma split_zero m b r :
 mk6 *> behind_gap m b r=objsV [dead m b] r.
Proof.
 unfold behind_gap,dead,objsV. cbv zeta. rewrite dts_dtsN,Z_N_nat.
 replace (qS m-1)%nat with (S (shortP m)) by (unfold qS,shortP;lia). reflexivity.
Qed.
Theorem sweep_at m b r s : Nat.odd m=true ->
 ChildAt m b (behind_gap m b r) s -> Swept m b r s.
Proof.
 intros H HC.
  destruct (child_rep m b _ _ H HC) as (W & nf & gf & HR & HG & EC & R).
  pose proof (entry_total _ _ _ _ _ HR HG EC) as EN.
  destruct (train_even m b H W gf HR (ls 0inf (map N.to_nat (pinchK m) ++ KA)) nf
    r) as (V & G & k & HV & T & EQ).
  exists V,G,k. split; [exact HV|]. split.
  - rewrite EQ, Nat2Z.inj_add, EN. reflexivity.
  - rewrite split_zero in R. exact (progress_evstep_trans _ _ _ _ R T).
Qed.
Theorem sweep_first m b r : Nat.odd m=true -> Fin r ->
 Swept m b r (empty_pinch m b r).
Proof.
 intros H F.
 assert (P:Fin (behind_gap m b r)).
 { unfold behind_gap. apply Fin_pow,Fin_trainR,Fin_app,Fin_pow. exact F. }
 pose proof (pinch_child m b _ H P) as HC.
 exact (sweep_at m b r _ H HC).
Qed.
Theorem sweep_zero m b a t Gx R s : Nat.odd m=true ->
 TailZero m b a t Gx R s ->
 let ka:=(S m+2)%nat in let i:=(i0K ka+(a-2))%nat in
 exists g, 3*Z.of_nat g=14-lin3e83_law.tokJ ka (i+2) 2 /\
 Swept m b (last_side ka g (remaining_side ka i t Gx R)) s.
Proof.
 intros H (g & E & ->) ka i.
 exists g. split;[exact E|]. apply sweep_first;[exact H|].
 unfold last_side,remaining_side.
 apply Fin_app,Fin_pow,Fin_trainR,Fin_app,Fin_pow,Fin_app,Fin_pow,Fin_trailR,Fin_app,Fin_pow,Fin_den.
Qed.
End lin3e455_front.
