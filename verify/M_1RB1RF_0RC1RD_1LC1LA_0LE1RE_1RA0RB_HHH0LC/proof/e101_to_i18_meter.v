(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e74_to_e76_ev e70_to_e84_gen b2_to_d1_level2 b2_to_s3_walk c3_to_d16_seeds d0_to_e18_cycle d18_to_d26_hand d27_to_d36_late
 e101_to_e106_link e136_to_e608_balance e15_to_e17_bval e17_to_e54_endl e21_to_e196_balance e22_to_e57_ev e25_to_e67_next e35_to_e702_origin
 e50_to_e87_run e56_to_e84_odd e63_to_e72_lev e72_to_e76_num e74_to_e96_ind e77_to_e98_inst e83_to_e105_model e89_to_e493_accept e93_to_e191_boundary
 e98_to_e106_ev e9_to_e16_pi r2_to_r6_sym r_to_t_count lin3c1_entry.
From L3 Require lin3d38_level0 lin3e109_num.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e101_land.
Import lin3t_round lin3b1_jump lin3d18_frame lin3e9_unit lin3e15_psi lin3r20_round lin3r20_jumpc.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma Kc_hb P hb : Kc (FO P t1) (regN hb) = ((if hb then 4 ^ Z.of_nat (S P) else 0) - 4 * Z.of_nat P - 10)%Z.
Proof.
  unfold Kc, offR, baseF. cbn [isOdd levF]. pose proof (lin3e17_law.LpN_Z P) as EL.
  destruct hb; cbn [regN N.eqb Pos.eqb tlen tc length]; lia.
Qed.
End lin3e101_land.

Module lin3e140_dth.
Import lin3r_rules lin3r_round lin3d25_train lin3d38_level0 lin3e23_body lin3e56_memo lin3e72_ind lin3e17_any lin3e82_word lin3d28_dd.
Local Open Scope Z_scope.
(* The end of the small register: its head digit is zero and it dies in
   the gap G in front of the next train. *)
Theorem death_pinch q Z n G K r : (2 <= q)%nat -> length Z = q ->
  Forall (le 2%nat) K ->
  12 * Z.of_nat q <= Ew Z ->
  let gd := lin3e136_gap.gdead q (Ew Z - Z.of_N G) in
  0 <= gd ->
  exists X : nat, (2 <= X)%nat /\
    Z.of_nat X = Z.of_nat (n + lin3e107_cfold.cl lin3e93_sweep.KE [0%nat] Z) + Ew Z + lin3e93_sweep.p4 (S q)
                 - 4 * Z.of_nat q - 3 /\
    lin3e93_sweep.cfgK lin3e93_sweep.KE [0%nat] Z (ls 0inf (K ++ lin3d24_leftend.KA)) n ([S0]^^(N.to_nat G) *> r) -[tm]->+
    Barr0 (retS K ([S0]^^(X - 2) *> train Short q (Z.to_nat gd) r)).
Proof.
  intros Hq HL HK HV gd Hg.
  assert (HR : lin3e93_sweep.Rep (lin3e93_sweep.KE, [0%nat], q, Ew Z - Z.of_N G) Z G).
  { unfold lin3e93_sweep.Rep. split; [intro E0; subst Z; cbn in HL; lia|]. split; [exact HL|].
    split; [reflexivity|]. unfold Eh. cbn [hv]. lia. }
  destruct (lin3e136_gap.death lin3e93_sweep.KE 0 q _ Z G Hq HR ltac:(lia) Hg (ls 0inf (K ++ lin3d24_leftend.KA)) n r) as (X & R1 & EX).
  cbn [lin3e136_gap.tofs] in EX. apply progress_evstep in R1.
  assert (HP4 : 0 < lin3e93_sweep.p4 (S q)) by (rewrite lin3e93_sweep.p4_eq; apply Z.pow_pos_nonneg; lia).
  assert (HX2 : (2 <= X)%nat) by lia.
  exists X. split; [exact HX2|]. split; [lia|].
  rewrite <- open_train by lia.
  eapply evstep_progress_trans; [exact R1|]. exact (lin3h84_ice.ice_walk X K _ _ HX2 HK).
Qed.
Definition qS (m : nat) : nat := (2 * lp (seqL m) + 5)%nat.
End lin3e140_dth.

Module lin3e196_num.
Import lin3e70_step lin3e84_level lin3e16_child lin3e65_const lin3e56_memo lin3e67_step lin3e72_run lin3e72_ind lin3e140_dth lin3e17_any lin3e72_join.
Local Open Scope Z_scope.
Definition sizeC m := (4 * lp (seqL m) + 11)%nat.
Definition scale m := FF (2 * lp (seqL m) + 4).
(* The value of the register that the left end starts when it finds a
   blanks in front of a marker, less two. *)
Definition landingAt m a := levelTime (S m) (seqL m) - eAz (S (S m)) - a - 2
                            - 4 ^ Z.of_nat (S (sizeC m)) - 3 * Z.of_nat (sizeC m) - 3.
Lemma scale_square m : 4 ^ Z.of_nat (S (sizeC m)) = scale m ^ 2.
Proof. unfold scale, FF, sizeC. rewrite <- Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma scale_q m : 4 ^ Z.of_nat (S (qS m)) = scale m.
Proof. unfold scale, FF, qS. f_equal. lia. Qed.
Theorem both_tA m :
  4 * scale m ^ 2 + 100 * scale m <= 3 * levelTime (S m) (seqL m) <= 5 * scale m ^ 2 - 100 * scale m.
Proof.
  exact (proj2 (level_time (S m) (seqL m) ltac:(lia) (seq_level m))).
Qed.
Theorem landing_bound m a : Nat.odd m = true -> 0 <= a <= 3 * scale m ->
  100 * Z.of_nat (sizeC m) + 100 <= scale m /\
  scale m <= landingAt m a /\
  scale m ^ 2 <= 3 * landingAt m a <= 2 * scale m ^ 2.
Proof.
  intros Ho B. destruct (n_ev m Ho) as [Hm He].
  destruct (factsE (S m) (seqL m) Hm He (seq_level m)) as (P & A & L & _ & _ & _ & _ & _ & Q0 & _ & FQ & _).
  fold (scale m) in FQ. pose proof (both_tA m) as T.
  unfold landingAt. rewrite scale_square. unfold sizeC, eAz. rewrite aL_S. lia.
Qed.
End lin3e196_num.

Module lin3e140_val.
Import lin3e76_res lin3e72_ind lin3e95_even lin3e17_any lin3e72_join lin3e140_dth lin3b1_jump lin3e106_ev lin3e196_num lin3r_rules lin3e69_seq
 lin3e74_cyc lin3e56_memo lin3c1_entry.
Local Open Scope Z_scope.
(* The register on the left end of an odd m, once the pile is read. Its value and the marker that its death leaves are
   known only within bounds: nothing behind it depends on more. *)
Lemma small_end m : Nat.odd m = true -> exists w c n,
  length w = qS m /\ (c <= 48 * lp (seqL m) + 152)%nat /\ (Ew w + Z.of_nat c) mod 4 = 0 /\
  12 * Z.of_nat (qS m) <= Ew w /\ Ew w + Z.of_nat c <= scale m /\
  scale m <= Z.of_nat (n + lin3e107_cfold.cl lin3e93_sweep.KE [0%nat] w) + Ew w + lin3e93_sweep.p4 (S (qS m))
    - 4 * Z.of_nat (qS m) - 5 <= 3 * scale m /\
  forall Z, lin3e13_turn.ready (stopStack (S m) (seqL m)) ([S0]^^c *> Z) -[tm]->* lin3e93_sweep.cfgK lin3e93_sweep.KE [0%nat] w (stopBase (S m) (seqL m)) n Z.
Proof.
  intro Ho. destruct (n_ev m Ho) as [Hm He]. pose proof (seq_level m) as HL.
  pose proof (KspE_bounds (S m) (seqL m) ltac:(lia) HL) as K. pose proof (ClE_cap (S m) (seqL m) ltac:(lia) HL) as C.
  unfold ClE, KspE in *. pose proof (lev_am (S m) (seqL m) ltac:(lia) HL) as Am. fold (scale m) in C.
  pose proof (stop_range (S m) (seqL m) ltac:(lia) HL) as Y. pose proof (P4_big (S m) (seqL m) ltac:(lia) HL) as PL.
  destruct (stop_back (S m) (seqL m) ltac:(lia) HL) as (w & c & n & _ & L & Cc & [d C4] & V & Cn & Run).
  rewrite He in V, Cn, Run, Y. cbn [lin3e9_unit.hdd] in V, Cn, Run.
  assert (H4 : length w = qS m) by (rewrite L; unfold qS; lia).
  destruct (Ew_mod4 w) as [z Z4].
  assert (XP : Z.of_nat (lp (seqL m)) < 4 ^ Z.of_nat (lp (seqL m))) by (apply Z.pow_gt_lin_r; lia).
  assert (PP : 1000000 * 4 ^ Z.of_nat (lp (seqL m)) <= 4 ^ Z.of_nat (lp (seqL m)) * 4 ^ Z.of_nat (lp (seqL m))) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Q : scale m = 4096 * (4 ^ Z.of_nat (lp (seqL m)) * 4 ^ Z.of_nat (lp (seqL m)))) by (rewrite <- scale_q, <- (double_power _ 6); unfold qS; do 2 f_equal; lia).
  replace (4 ^ Z.of_nat (2 * lp (seqL m) + 6)) with (scale m) in V by (rewrite <- scale_q; unfold qS; do 2 f_equal; lia).
  exists w, c, n. split; [exact H4|]. split; [exact Cc|]. split; [clear - Z4 C4; lia|]. unfold qS in *.
  split; [lia|]. split; [lia|]. split; [|intro Z; rewrite lin3e136_gap.cfgK_P by discriminate; exact (Run Z)].
  rewrite lin3e136_gap.cl_P by (try discriminate; reflexivity). rewrite H4.
  change (lin3e82_word.hc [0%nat]) with 3%nat. change (tlen (lin3e93_sweep.kT lin3e93_sweep.KE)) with 0%nat.
  rewrite lin3e93_sweep.p4_eq. replace (S (2 * lp (seqL m) + 5)) with (S (qS m)) by reflexivity. rewrite scale_q. lia.
Qed.
End lin3e140_val.

Module lin3e196_contact.
Import lin3e70_step lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d18_frame lin3d24_leftend lin3e16_child lin3s7_blk
 lin3e15_psi lin3r13_psi lin3e16_turn lin3e17_word lin3e69_seq lin3e56_memo lin3e72_ind lin3e72_join lin3e84_seq lin3e69_lci lin3e9_unit lin3e17_any
 lin3e82_word lin3e93_sweep lin3e107_cfold lin3e101_land lin3e136_gap lin3e196_num lin3d38_level0 lin3e23_body lin3e25_body lin3e101_root.
Local Open Scope Z_scope.
Lemma c_zero m : cO (sizeC m) 0 = 7 * Z.of_nat (sizeC m) + 12.
Proof.
  pose proof (seq_level m) as HL.
  destruct (stats (S m) _ (lev_p (S m) (seqL m) ltac:(lia) HL)) as (_ & _ & _ & EK & _).
  rewrite cO0_k. unfold k1, sizeC. rewrite EK. lia.
Qed.
(* A phase in the upper region is a register with head digit zero. Its
   word, its value and its cells are read off the phase. *)
Lemma upper_register P s : (s <= 2 * LpN P)%N -> 4 ^ Z.of_nat (S P) + 3 <= psi (FO P tE) s ->
  exists W, W <> [] /\ length W = P /\ Ew W = psi (FO P tE) s - 4 ^ Z.of_nat (S P) + 4 * Z.of_nat P + 9 /\
    regP [0%nat] W = enc (phiON P s).
Proof.
  intros Hs H. pose proof (lin3e17_law.LpN_Z P) as L.
  set (r := (s - LpN P - 1)%N). assert (Hr : (1 <= r < LpN P)%N).
  { rewrite psiO_cells in H. unfold cO in H. unfold r. lia. }
  assert (Es : stOf P true r = s) by (change (r + (LpN P + 1) = s)%N; unfold r; lia).
  assert (OK : okG (blkN P r)) by (apply blk_okG; lia). pose proof (blkN_length P r) as HL.
  pose proof (idx_blkN P r ltac:(lia)) as I. exists (blkN P r).
  split; [intro D; rewrite D in HL; cbn [length] in HL; subst P; cbn in Hr; lia|]. split; [exact HL|].
  pose proof (stOf_psi_G P true _ OK HL) as T. pose proof (reg_phi P true _ OK HL) as [R _].
  rewrite I, Es in T, R. rewrite psi_t1, Kc_hb in T. split; [lia|exact (eq_sym R)].
Qed.
(* The left end answers a blanks and a marker with a new register, in
   front of whatever stands behind. *)
Theorem child_rep m a X : Nat.even m = false -> Fin X ->
  FF (2 * lp (seqL m) + 4) <= a + 2 -> 4 * Z.of_nat (sizeC m) + 12 <= landingAt m a ->
  exists W n G, Rep (K1, [0%nat], sizeC m, landingAt m a) W G /\
    Z.of_nat (n + cl K1 [0%nat] W + N.to_nat G) =
      levelTime (S m) (seqL m) - landingAt m a + 4 * Z.of_nat (sizeC m) + 4 - 4 ^ Z.of_nat (S (sizeC m)) /\
    Barr0 (retS (map N.to_nat (pinchK m)) ([S0]^^(Z.to_nat a) *> mk6 *> X)) -[tm]->+
    cfgK K1 [0%nat] W (ls 0inf (map N.to_nat (pinchK m) ++ KA)) n ([S0]^^(N.to_nat G) *> mk6 *> X).
Proof.
  intros Ew HX F0 I.
  assert (AP : 0 <= a).
  { pose proof (Z.pow_le_mono_r 4 1 (Z.of_nat (2 * lp (seqL m) + 4 + 2)) ltac:(lia) ltac:(lia)) as F. unfold FF in F0. lia. }
  destruct (child_short m (Z.to_N a) O X Ew ltac:(lia) HX) as (sf & nf & gf & S1 & U & C & R).
  rewrite Z_N_nat in R. rewrite Z2N.id in U by exact AP.
  assert (EP : S (lp (seqL (S m))) = sizeC m) by (unfold sizeC; rewrite lp_S; lia).
  rewrite EP in S1, U, R. unfold landingAt in *. pose proof (c_zero m) as E.
  rewrite (one_marker.UO_psi _ _ S1) in U.
  destruct (upper_register (sizeC m) (N.of_nat sf) ltac:(rewrite LpN_eq; lia) ltac:(lia)) as (W & NE & HL & T & ES).
  assert (EC : Z.of_nat (cl K1 [0%nat] W) = cO (sizeC m) (N.of_nat sf) + 1)
    by (change (cl K1 [0%nat] W) with (rl (regP [0%nat] W) + 1)%nat; rewrite ES; unfold cO; lia).
  exists W, nf, (N.of_nat gf). split; [|split].
  - split; [exact NE|]. split; [exact HL|]. split; [reflexivity|]. unfold Eh. cbn [hv]. lia.
  - rewrite psiO_cells in U. lia.
  - rewrite cfgK_P by discriminate. cbn [kT]. rewrite ES, phiON_eq, Nat2N.id. exact R.
Qed.
End lin3e196_contact.

Module lin3e140_gap.
Import lin3b1_jump lin3e16_child lin3e35_kap lin3e35_cst lin3e72_ind lin3e76_gap lin3e35_hcr lin3e36_res lin3e72_join lin3e93_sweep lin3e140_dth
 lin3e196_num lin3e89_arr lin3e83_law lin3e89_tokj lin3e98_real lin3e56_memo.
Local Open Scope Z_scope.
Definition lastTok m := tok1 (S m + 2) (listEnd (S m + 2) - 1).
(* The token before the final gap. The square of fZ = scale m / 4
   dominates every other term, and all terms but one are 0 mod 4. *)
Theorem last_token m : 250 * scale m <= lastTok m /\ 4 * lastTok m <= scale m ^ 2 /\ lastTok m mod 4 = 3.
Proof.
  set (ka := (S m + 2)%nat). assert (Hk : (3 <= ka)%nat) by (unfold ka; lia).
  pose proof (lin3e78_old.last_fits ka Hk) as HF. pose proof (lin3e78_old.list_long ka Hk) as H4. unfold lin3e78_old.fits in HF.
  pose proof (seq_level m) as HL.
  set (i := (listEnd ka - 1)%nat).
  pose proof (P0K_real (S m) (seqL m) ltac:(lia) HL) as EP. fold ka in EP.
  pose proof (WK_real (S m) (seqL m) ltac:(lia) HL) as EW. fold ka in EW.
  pose proof (GK_room (S m) (seqL m) ltac:(lia) HL i 1 ltac:(unfold i, ka in *; lia)) as R. fold ka in R. change (16 ^ Z.of_nat 1) with 16 in R.
  destruct (GK_mod4 (S m) (seqL m) i ltac:(lia) HL) as [z Z0]. fold ka in Z0.
  pose proof (tok1_15 ka i Hk) as T. change (tok1 ka i) with (lastTok m) in T.
  assert (B : 1000000 * Z.of_nat (P0K ka) <= 4 ^ Z.of_nat (lp (seqL m))).
  { pose proof (P0_ge ka Hk). pose proof (Z.pow_gt_lin_r 2 (Z.of_nat (lp (seqL m))) ltac:(lia) ltac:(lia)) as L.
    assert (2 ^ 40 <= 2 ^ Z.of_nat (lp (seqL m))) as M by (apply Z.pow_le_mono_r; lia). change (2 ^ 40) with 1099511627776 in M.
    change 4 with (2 * 2). rewrite Z.pow_mul_l.
    pose proof (Z.mul_le_mono_nonneg_r _ _ (2 ^ Z.of_nat (lp (seqL m))) ltac:(lia) M). lia. }
  assert (S4 : scale m = 4 * fZ ka).
  { rewrite (fZ_pow ka Hk). unfold scale, FF. rewrite EP, <- Z.pow_succ_r by lia. f_equal. lia. }
  assert (Ef : fZ ka = 4 * (wZ ka * wZ ka)) by reflexivity.
  assert (Ew : wZ ka = 16 * 4 ^ Z.of_nat (lp (seqL m))) by exact EW.
  assert (Ed : dZK ka = 30 * wZ ka + 505 * (3 * Z.of_N (lK ka) + 1) - 16) by exact (dZ ka Hk).
  pose proof (lK_Z ka ltac:(lia)) as U. replace (Z.of_nat ka) with (Z.succ (Z.of_nat (S m + 1))) in U by lia. rewrite Z.pow_succ_r in U by lia.
  assert (Ep : pK ka = 23 * Z.of_N (lK ka) + 4) by (unfold pK, P0K; lia).
  unfold pK in Ep. rewrite Ep in B.
  rewrite S4. unfold tok15, fee15 in T. unfold pK in T. rewrite Ep in T.
  assert (EK : price_at ka i = 29 * Z.of_N (GK ka i) + 2 * dZK ka - 3 * (23 * Z.of_N (lK ka) + 4) - 11) by (unfold price_at, pK; rewrite Ep; reflexivity).
  revert T EK S4 R Z0 Ef Ew Ed U B. generalize (4 ^ Z.of_nat (lp (seqL m))) (4 ^ Z.of_nat (S m + 1)) (Z.of_N (GK ka i)) (dZK ka) (fZ ka) (price_at ka i) (lastTok m) (N2Z.is_nonneg (lK ka)) (N2Z.is_nonneg (GK ka i)).
  generalize (wZ ka) (Z.of_N (lK ka)). clear. intros w l W u G d F K t L0 G0 T EK _ R Z0 Ef Ew Ed U B.
  assert (WW : 1000000 * W <= W * W) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (F2 : F = 1024 * (W * W)) by (rewrite Ef, Ew; ring).
  assert (K2 : 0 <= 2 * K <= F) by lia.
  pose proof (Z.mul_le_mono_nonneg_l _ _ F ltac:(lia) (proj2 K2)). pose proof (Z.mul_nonneg_nonneg F K ltac:(lia) ltac:(lia)).
  assert (100000 * F <= F * F) by (apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Z.pow_2_r. split; [lia|]. split; [lia|].
  assert (FF4 : F * F = 4 * (256 * (W * W) * F)) by (rewrite F2 at 1; ring).
  assert (FK4 : F * K = 4 * (256 * (W * W) * K)) by (rewrite F2; ring).
  rewrite FF4, FK4 in T. lia.
Qed.
(* The gap behind the dead register, less two cells, is as wide as any marker that the register reads later, and it
   leaves the residue one. *)
Definition deadGap m g := scale m <= g /\ 4 * g <= scale m ^ 2 /\ g mod 4 = 1.
Theorem gap_range m V : 12 * Z.of_nat (qS m) <= V <= scale m -> V mod 4 = 0 -> deadGap m (lin3e136_gap.gdead (qS m) (V - (lastTok m - 2))).
Proof.
  intros B X. destruct (last_token m) as (T & U & M).
  pose proof (lin3e35_hcr.pow4_L (qS m - 1)) as L. replace (S (qS m - 1)) with (qS m) in L by (unfold qS; lia). rewrite LpN_eq, nat_N_Z in L.
  pose proof (scale_q m) as E. unfold deadGap, lin3e136_gap.gdead. rewrite p4_eq, E.
  rewrite Nat2Z.inj_succ, Z.pow_succ_r in E by lia. lia.
Qed.
End lin3e140_gap.

Module lin3i18_meter.
(* The pinch, the fold and the line start with one bound on the cells
   passed so far. It is far from tight. The rear only needs that it lies
   below the altitude of a row (lin3i18_cap.meter_limit). *)
Import lin3r_round lin3d24_leftend lin3e56_memo lin3e72_ind lin3e84_seq lin3e107_cfold lin3e17_any lin3e93_sweep lin3e140_dth lin3e196_num
 lin3e196_contact.
Local Open Scope Z_scope.
Definition startCap m : Z := 4 ^ (6 * Z.of_nat (lp (seqL m)) + 60).
(* The register restarts in front of the dead one. Its value lies in the middle third of its range. *)
Theorem pinch_rep m a X : Nat.odd m = true -> lin3e25_body.Fin X -> scale m <= a <= 3 * scale m ->
  exists I W n G, scale m ^ 2 <= 3 * I <= 2 * scale m ^ 2 /\
    Rep (K1, [0%nat], sizeC m, I) W G /\ Z.of_nat (n + clS (K1, [0%nat], sizeC m, I) W + N.to_nat G) <= startCap m /\
    lin3d38_level0.Barr0 (lin3e23_body.retS (map N.to_nat (pinchK m)) ([S0]^^(Z.to_nat a) *> lin3c3_marker.mk6 *> X)) -[lin3r_rules.tm]->+
    cfgS (K1, [0%nat], sizeC m, I) W (ls 0inf (map N.to_nat (pinchK m) ++ KA)) n ([S0]^^(N.to_nat G) *> lin3c3_marker.mk6 *> X).
Proof.
  intros Ho HX Ha. assert (Ew : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (landing_bound m a Ho ltac:(lia)) as (S100 & L0 & L1). pose proof (both_tA m) as T.
  destruct (child_rep m a X Ew HX) as (W & n & G & HR & EC & Run).
  - fold (scale m). lia.
  - lia.
  - exists (landingAt m a), W, n, G. split; [exact L1|]. split; [exact HR|]. split; [|exact Run].
    assert (E : startCap m = 4 ^ 42 * scale m ^ 3).
    { rewrite <- scale_q, <- Z.pow_mul_r, <- Z.pow_add_r by lia. unfold startCap, qS. f_equal. lia. }
    change (clS _ W) with (cl K1 [0%nat] W). rewrite EC, scale_square, E.
    pose proof (Z.pow_le_mono_r (scale m) 2 3 ltac:(lia) ltac:(lia)).
    change (4 ^ 42) with 19342813113834066795298816. lia.
Qed.
End lin3i18_meter.
