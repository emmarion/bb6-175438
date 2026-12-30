(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds c4_to_e30_gen d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb
 d27_to_d36_late d27_to_s14_ffast e0_to_e0_fastphi e17_to_e54_endl e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e50_to_e54_e3end e50_to_e87_run
 e56_to_e71_step e56_to_e84_odd e63_to_e72_lev e68_to_e70_alg e70_to_e84_gen e72_climb_to_climb e72_to_e76_num e74_to_e76_ev e74_to_e91_irr e77_to_e98_inst e78_to_e89_e83
 r2_to_r6_sym r_to_t_count.
From L3 Require lin3e75_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e75_all.
Import lin3e22_stop lin3e56_memo lin3e69_seq lin3e72_ind lin3e72_join lin3e72_climb lin3e74_cyc lin3e75_word.
Definition jwN (n : nat) : nat := if Nat.even n then (n + 7)%nat else (n + 6)%nat.
Theorem wins_all n :
  winsB (lp (seqL n)) (S n + 5) (jwN n) (S n + 2) ((jwN n + 2) / 2) = true.
Proof.
  destruct (memo_seq_closed n) as (_ & HN & HL & _).
  destruct (win_size (S n) (seqL n) ltac:(lia) HN HL).
  assert (W : (n+6 <= jwN n <= n+7)%nat) by (unfold jwN; destruct (Nat.even n); lia).
  apply wins; [unfold Base; lia|lia|lia| | |].
  - unfold jwN. destruct (Nat.even n) eqn:E; rewrite Nat.odd_add; unfold Nat.odd; rewrite E; reflexivity.
  - pose proof (Nat.div_mod_eq (jwN n+2) 2). pose proof (Nat.mod_upper_bound (jwN n+2) 2 ltac:(lia)). lia.
  - rewrite lin3s7_blk.pow4_S. pose proof (kap4 (S n) (seqL n) ltac:(lia) HN HL).
    pose proof (lev_pa (S n) (seqL n) ltac:(lia) HN HL). lia.
Qed.
End lin3e75_all.

Module lin3e78_real.
Import lin3r_rules lin3r_round lin3b1_jump lin3c2_coll lin3c2_phi lin3d25_comp lin3d26_debris lin3d27_death lin3e13_turn lin3e23_body lin3e23_seq
 lin3e25_body lin3e65_lock lin3e35_kap lin3e56_memo lin3e63_step lin3e74_cyc lin3e76_gap lin3e76_res lin3e36_res lin3e29_chain lin3e16_res
 lin3e71_step lin3e22_stop lin3e78_old lin3e36_resK lin3e79_pop lin3t_round lin3k_phi.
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
Lemma WOv_mem X : lin3m2_ahalf.WOv (2 * p + 4) *> X = D7 (Vpl (S P0)) X.
Proof.
  pose proof HR as (_ & HN & HL & _). rewrite (P0K_real m0 l Hm HN HL), lin3e13_turn.WOv_D7.
  replace (2*p+4) with (S (2*p+3)) by lia. reflexivity.
Qed.
Variables (Fb0 : N) (R0 R : side) (G : nat).
Local Notation tape := (history m0 l Fb0 R0).
Local Notation gap0 := (gapZ p c K ka gA gB Fb0 0).
Local Notation tailR := ([S0]^^G *> R).
Local Notation visits a n := (map (fun i => N.to_nat (GK ka i)) (rev (seq a n))).
(* At offset zero the first gap contributes one more visit.
   At offset one it is already the terminal block of zeros. *)
Definition first_gap a :=
  [S0]^^(Z.to_nat gap0) *> R0 = [S0]^^4 *> memR P0 4 (visits a (1-a)) tailR.
Lemma visit_mem a : a <= 1 -> first_gap a -> forall j, 1 <= j <= k ->
  [S0]^^(N.to_nat (GK ka j)) *> tape j = memR P0 4 (visits a (S j-a)) tailR.
Proof.
  intros A B. pose proof HR as (_ & HN & HL & _).
  induction j as [|j IH]; intro J; [lia|].
  cbn [history]. rewrite WOv_mem.
  replace (S (S j)-a) with (S (S j-a)) by lia.
  rewrite seq_S, rev_app_distr. replace (a + (S j-a)) with (S j) by lia.
  cbn [rev app map memR]. destruct j as [|j].
  - change (tape 0) with R0. unfold first_gap in B. rewrite B. reflexivity.
  - rewrite (gap_nat m0 l Hm HN HL Fb0 j ltac:(lia)), zeros_add, (IH ltac:(lia)). reflexivity.
Qed.
Lemma death_visits a j n nn L :
  (lin3d27_death.Kd P0 <= Z.of_nat G - lin3d25_comp.Uout P0)%Z ->
  a <= 1 -> first_gap a -> 1 <= j <= k -> a+n = S j -> fitsK ka nn -> j <= i0K ka + nn ->
  SA p (map N.to_nat (lTkA l)) (Z.to_nat gA) (Z.to_nat gB) 0 Fb0 R0 -[tm]->+
  cfgR L 2 (enc (phiO (2*p+3) (2*Lp (2*p+3)-2))) ([S0]^^(N.to_nat (GK ka j)) *> tape j) ->
  exists g', Z.of_nat g' = (Z.of_nat G - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0)%Z /\
  SA p (map N.to_nat (lTkA l)) (Z.to_nat gA) (Z.to_nat gB) 0 Fb0 R0 -[tm]->+
  lin3w_wipe.CHr (resN L (map (chk ka) (seq a n))) (dstk (lin3d27_death.Mdeath P0 2)) (repeat Tp 7)
                 (lin3d31_death.DdE *> [S0]^^g' *> R).
Proof.
  intros Hroom A B J E F M Stop. pose proof HR as (_ & HN & HL & _).
  assert (HP : 1 <= P0) by (unfold P0K; lia).
  destruct (lin3d31_death.death_casc_E P0 HP (resN L (map (chk ka) (seq a n))) 2 G R Hroom) as (g' & Eg & Hd).
  exists g'. split; [exact Eg|]. eapply progress_trans; [|exact Hd].
  eapply progress_evstep_trans; [exact Stop|].
  rewrite <- (P0K_real m0 l Hm HN HL), (visit_mem a A B j J).
  replace (S j-a) with n by lia. exact (visit_loop ka nn a n ltac:(lia) F ltac:(lia) L tailR).
Qed.
End Real.
#[local] Unset Default Proof Using.
End lin3e78_real.

Module lin3e78_seq.
Import lin3e23_seq lin3e23_end lin3e29_chain lin3e36_res lin3e56_memo lin3e65_lock lin3e71_step lin3e74_cyc lin3e74_c0 lin3e76_gap.
Lemma initial_gap m0 l : (1 <= m0)%nat -> RealL m0 l -> lNA l <= WB (lp l) - 2 ->
  let B := Z.to_N (Fb1Z (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l)) in
  Good m0 l 0 B /\
  gapZ (lp l) (lc l) (KfL (lp l)) (m0 + 2) (lgA l) (lgB l) B 0 = 4 + Z.of_N (GK (m0 + 2) 0).
Proof.
  intros Hm HR HNA B. pose proof HR as (_ & HN & HL & _).
  unfold B, gapZ. cbn [FbQ]. rewrite (Fb1_val m0 l Hm HR HNA).
  destruct (visit_ready m0 l Hm HN HL 0 _ ltac:(lia) (Z.le_refl _)) as [G E].
  split; [exact G|]. rewrite E. lia.
Qed.
End lin3e78_seq.

Module lin3e84_seq.
Import lin3r_rules lin3c3_marker lin3d38_level0 lin3e22_chk lin3e23_body lin3e25_body lin3e65_const lin3e65_lock lin3e69_lci lin3e56_memo lin3e63_step
 lin3e67_step lin3e70_step lin3e72_ind lin3e74_cyc lin3e72_join lin3e74_c0 lin3e74_run lin3e84_odd lin3e84_even.
Definition pinchK (n : nat) : list N := tailAt n (seqL n).
Definition tAS (n : nat) : Z := if Nat.even n then tAz (seqL n) else tAzE (seqL n).
Definition tpS (n : nat) : Z := tAS n + eBz (S (S n)) - eAz (S (S n)).
Definition cFS (n : nat) : Z :=
  tAS n + 8 * LN_ (lp (seqL (S n))) - 3 * Z.of_nat (lp (seqL (S n))) + 178 * aL (S (S n)) + 53.
Definition thrS (n : nat) : Z :=
  cFS n + EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2)) + 6 * Z.of_nat (lp (seqL (S n))) + 20.
Lemma lp_S n : lp (seqL (S n)) = (4 * lp (seqL n) + 10)%nat.
Proof. reflexivity. Qed.
Import lin3d16_seeds lin3d25_train lin3d26_debris lin3d27_death lin3e16_child
 lin3e57_fun lin3e69_easy lin3e69_seq lin3e70_chk lin3e71_step lin3e67_next lin3e84_gen.
Theorem pinch_seq n (a : N) (G : nat) X : cFS n <= Z.of_N a -> Fin X ->
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> mk6 *> [S0]^^G *> X)) -[tm]->+
  lin3e23_end.Start (lp (seqL (S n))) (map N.to_nat (lTkA (seqL (S n))))
    (Z.to_N (lin3e23_end.G0Z (lp (seqL (S n))) (KfL (lp (seqL (S n)))) (S (S n) + 2))) (Z.to_N (Z.of_N a - cFS n))
    (mk6 *> [S0]^^G *> X).
Proof.
  intros Ha HX. rewrite (G0_seq (S n)).
  pose proof (memo_seq_closed n) as R. pose proof R as (_ & _ & (Ep & _) & _).
  pose proof (memo_seq_closed (S n)) as (_ & N & Lk & _).
  set (m := S (S n)) in *. set (p := lp (seqL (S n))) in *.
  assert (M : (1 <= m)%nat) by (unfold m; lia).
  pose proof (lev_Q m _ M Lk) as EQ.
  destruct (lev_U m _ M N Lk) as (_ & EU & EKd).
  destruct (lev_Gs m _ M N Lk) as (HGs & EGs).
  pose proof (lev_pa m _ M N Lk) as Pa. pose proof (lev_Lp m _ M N Lk) as PL.
  fold p in EQ, EU, EKd, EGs, Pa, PL.
  pose proof (lvK (S n) _ Ep) as EK. apply Z.eqb_eq in EK. rewrite Uo_eq, Kt_eq in EK.
  pose proof (lvU (S n) _ Ep) as HzA. apply Z.leb_le in HzA. rewrite Uo_eq in HzA.
  assert (PS : p = (4 * lp (seqL n) + 10)%nat) by apply lp_S.
  replace (4 * lp (seqL n) + 11 - 1)%nat with p in EK by lia.
  replace (4 * lp (seqL n) + 11)%nat with (pk (S m)) in HzA by lia.
  destruct (prefixes n _ R) as (HK & Lo & Run). unfold timeAt in Lo, Run.
  fold (tAS n) in Lo, Run. fold (pinchK n) in HK, Run. fold m in Run.
  destruct (paired m (tAS n) ltac:(nia)) as (HA & HB & EA & _ & Delta).
  fold (tpS n) in HB, Delta.
  pose proof (Run (tAS n) ltac:(destruct (Nat.even n); nia)) as PA.
  unfold cFS in Ha |- *. fold p m in Ha |- *.
  pose proof (Run (Z.of_N (a + 2)) ltac:(destruct (Nat.even n); nia)) as PT.
  unfold prefixAt in PA, PT. rewrite N2Z.id in PT.
  replace (tAS n - tAS n + eAz m) with (eAk (S m)) in PA by lia.
  pose proof (pinch_gap m _ _ _ HK HB HA PA Delta HzA HGs a _ G X PT) as Step.
  replace (pk (S m) - 1)%nat with p in Step by lia.
  specialize (Step ltac:(unfold eAz in *; lia) ltac:(unfold eAz in *; lia) HX).
  replace (Z.to_N (6 * LN_ p - 298 * aL m - 122)) with (N.of_nat (GsP m))
    by (rewrite <- EGs, <- nat_N_Z, N2Z.id; reflexivity).
  replace (Z.to_N (Z.of_N a - (tAS n + 8 * LN_ p - 3 * Z.of_nat p + 178 * aL m + 53))) with
    (Z.to_N (Z.of_N (a + 2) - tAS n + eAz m - Kturn p - Kd p)) by (unfold eAz; lia).
  exact Step.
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
Proof. intro E. unfold pinchK, tailAt. rewrite E. reflexivity. Qed.
Lemma pinchK_even n : Nat.even n = false ->
  pinchK n = [2%N; reTokE (seqL n)] ++ deb (lp (seqL n)) (lc (seqL n)) (lgA (seqL n)) (lgB (seqL n)) (kOf (seqL n)) ++ lTkA (seqL n).
Proof. intro E. unfold pinchK, tailAt. rewrite E. reflexivity. Qed.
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
  destruct (memo_seq_closed n) as (_ & HN & HL & _). pose proof HN as (Hp & HgA & HgB & HC).
  exact (deb_dstk p (lc l) (lgA l) (lgB l) Hp HgA HgB HC k (lin3e69_seq.kOf_aff (S n) l ltac:(lia) HN HL)).
Qed.
End Stk.
End lin3e74_stk.

Module lin3e91_sweep.
Import lin3b1_jump lin3c3_marker lin3d24_leftend lin3d38_level0 lin3e63_step lin3e70_chk lin3e70_step lin3e72_ind lin3e72_join lin3e55_chk lin3e50_sweep
 lin3r_rules lin3r_round lin3t_round lin3e23_body lin3e25_body lin3e56_memo lin3e84_even lin3e84_seq lin3e74_stk lin3e77_real.
Lemma pinchK_ge2 n : Forall (le 2%nat) (map N.to_nat (pinchK n)).
Proof. exact (proj1 (prefixes n _ (memo_seq_closed n))). Qed.
Lemma forallb_of K : Forall (le 2%nat) (map N.to_nat K) -> forallb (N.leb 2) K = true.
Proof.
  induction K as [|t K IH]; intro H; [reflexivity|]. cbn [map] in H. cbn [forallb].
  apply andb_true_intro. split; [apply N.leb_le; pose proof (Forall_inv H); lia | apply IH, (Forall_inv_tail H)].
Qed.
Theorem leftO n : Nat.even n = true -> LbotO (seqL n) = ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Proof.
  intro E. unfold LbotO. rewrite (pinchK_odd n E), map_app, deb_seq, <- app_assoc. reflexivity.
Qed.
Theorem leftE n : Nat.even n = false -> LbotE (seqL n) = ls 0inf (map N.to_nat (pinchK n) ++ lin3d24_leftend.KA).
Proof.
  intro E. destruct (even_S n E) as [He H2n]. pose proof (memo_seq_closed n) as HR.
  destruct (evC_real (S n) (seqL n) H2n He HR) as (_ & _ & _ & _ & _ & _ & HmR0 & _).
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
Definition Lres (m : nat) : side :=
  if Nat.even m then LOd (S m) (seqL m) else LE (seqL m).
Definition DthAt (m : nat) (irr : bool) (gd : nat) (R : side) : Q * tape :=
  let k := kOf (seqL m) in
  let cnt := if Nat.even m then (if irr then k - 1 else k)%nat else (if irr then k else S k) in
  let ka := (S m + 2)%nat in
  lin3w_wipe.CHr (lin3e16_res.resN (Lres m) (map (lin3e78_old.chk ka) (seq (if irr then 1 else 0) cnt)))
    (lin3d26_debris.dstk (lin3d27_death.Mdeath (lin3e35_kap.P0K ka) 2)) (repeat Tp 7)
    (lin3d31_death.DdE *> [S0]^^gd *> R).
Definition nnL (m : nat) : nat :=
  if Nat.even m then (kOf (seqL m) - i0K (S m + 2) - 1)%nat else (kOf (seqL m) - i0K (S m + 2))%nat.
Definition specL (m : nat) : option (lin3e50_sweep.rst * N) :=
  if Nat.even m then specO (S m) (seqL m) else specE (seqL m).
Lemma Fin_farS f : PinF f -> exists X, lin3e25_body.Fin X /\ farS f = mk6 *> [S0]^^0 *> X.
Proof.
  destruct f as [P|P q g|Pb g' P]; cbn [PinF farS]; intro H; [| |contradiction].
  - exists (XO P). split; [apply Fin_XO|reflexivity].
  - exists (XE P q g). split; [apply Fin_XE|reflexivity].
Qed.
Import lin3r_rules lin3d38_level0 lin3e23_body lin3e75_all lin3e74_c0 lin3e74_cyc lin3e74_run lin3e72_join lin3e71_step lin3e78_real lin3e78_seq
 lin3e76_gap lin3e29_chain lin3e23_end lin3d27_death lin3e35_kap.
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
Local Notation gfar Fb0 := (lin3e91_chain.gfar n Fb0).
(* Both entrances stop on the same register. A regular entrance adds
   visit zero. An irregular entrance has already passed that visit. *)
Theorem at_death (irr : bool) Fb R0 R G :
  Fin R0 -> Good (S n) l 0 Fb ->
  first_gap (S n) l Fb R0 R G (if irr then 1 else 0)%nat ->
  lin3d27_death.Kd P0 <= Z.of_nat G - lin3d25_comp.Uout P0 ->
  exists g', Z.of_nat g' = Z.of_nat G - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
    SA p KAc (Z.to_nat (lgA l)) (Z.to_nat (lgB l)) 0 Fb R0 -[tm]->+ DthAt n irr g' R.
Proof.
  intros HF HG B Hroom. pose proof (memo_seq_closed n) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (wins_all n) as HW.
  set (a := if irr then 1%nat else 0%nat) in *.
  assert (A : (a <= 1)%nat) by (unfold a; destruct irr; lia).
  pose proof (death_visits (S n) l ltac:(lia) HR Fb R0 R G a) as D.
  unfold DthAt, Lres. cbv zeta. destruct (Nat.even n) eqn:E.
  - assert (Ho : Nat.odd (S n) = true) by (rewrite Nat.odd_succ; exact E).
    destruct (fits_odd (S n) l ltac:(lia) HN HL Ho) as (FT & I4 & IK).
    eapply (D (k-1)%nat); [exact Hroom | exact A | exact B | | | exact FT | |]; try (unfold a; destruct irr; lia).
    exact (odd_first_real (S n) l ltac:(lia) HR _ _ Fb R0 HW HF HG Ho).
  - assert (Ho : Nat.odd n = true) by (unfold Nat.odd; rewrite E; reflexivity).
    destruct (n_ev n Ho) as [H2 He].
    destruct (fits_even (S n) l H2 He HN HL) as (FT & I4 & IK & _).
    eapply (D k); [exact Hroom | exact A | exact B | | | exact FT | |]; try (unfold a; destruct irr; lia).
    exact (even_first_real (S n) l ltac:(lia) HR _ _ Fb R0 HW HF HG H2 He).
Qed.
Theorem start_death Fb0 R : Fin R -> Good0 (S n) l Fb0 ->
  lin3d27_death.Kd P0 + lin3d25_comp.Uout P0 + 4 <= gfar Fb0 ->
  exists g', Z.of_nat g' = gfar Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  lin3e23_end.Start p KAc G0 Fb0 R -[tm]->+
  DthAt n false g' R.
Proof.
  intros HF HG Hroom.
  pose proof (wins_all n) as HW.
  pose proof (lin3d27_death.Kd_nonneg P0) as K0.
  assert (U0 : 0 <= lin3d25_comp.Uout P0) by (apply lin3d18_frame.UO_nonneg; [right; reflexivity | pose proof (Lp_pos P0); lia]).
  set (G := (Z.to_nat (gfar Fb0) - 4)%nat).
  set (R0 := lin3m2_ahalf.WOv (2 * p + 4) *> [S0]^^(Z.to_nat (gfar Fb0)) *> R).
  pose proof (memo_seq_closed n) as HR.
  destruct (initial_gap (S n) l ltac:(lia) HR (na_seq n)) as [G1 E1].
  assert (B : first_gap (S n) l Fb1 R0 R G 0).
  { unfold first_gap, R0. rewrite E1, (WOv_mem (S n) l ltac:(lia) HR).
    replace (Z.to_nat (4 + Z.of_N (GK ka 0))) with (4 + N.to_nat (GK ka 0))%nat by lia.
    replace (Z.to_nat (gfar Fb0)) with (4 + G)%nat by (unfold G; lia).
    rewrite !zeros_add. reflexivity. }
  destruct (at_death false Fb1 R0 R G (Fin_R1 (S n) l ltac:(lia) HR (na_seq n) Fb0 R HF)
    G1 B ltac:(unfold G; lia)) as (g' & Eg & Hrun).
  unfold G in Eg.
  exists g'. split; [lia|].
  eapply progress_trans; [exact (start_SA (S n) l ltac:(lia) (memo_seq_closed n) (na_seq n) (jwN n) _ Fb0 R HW (gsb_seq n) HF HG)|].
  exact Hrun.
Qed.
End Seq.
Section Reg.
Variables (n : nat) (a : N) (G : nat) (X : side).
Hypothesis Ha : thrD n <= Z.of_N a.
Hypothesis HX : lin3e25_body.Fin X.
Local Notation Fb0 := (Z.to_N (Z.of_N a - cFS n)).
Local Notation P0 := (P0K (S (S n) + 2)).
Local Notation Rf := (mk6 *> [S0]^^G *> X).
Lemma Fin_Rf : lin3e25_body.Fin Rf.
Proof using HX. apply lin3e25_body.Fin_app; apply lin3e25_body.Fin_pow; exact HX. Qed.
Theorem pinch_death :
  exists gd : nat, Z.of_nat gd = gfar (S n) Fb0 - 4 - lin3d25_comp.Uout P0 - lin3d27_death.Kd P0 /\
  Barr0 (retS (map N.to_nat (pinchK n)) ([S0]^^(N.to_nat a) *> Rf)) -[tm]->+
  DthAt (S n) false gd Rf.
Proof using Ha HX.
  destruct (reg_prem n a Ha) as (Hc & HG & Hroom).
  destruct (start_death (S n) Fb0 Rf Fin_Rf HG Hroom) as (gd & Eg & R).
  exists gd. split; [exact Eg|]. exact (progress_trans _ _ _ _ (pinch_seq n a G X Hc HX) R).
Qed.
End Reg.
End lin3e96_ind.
