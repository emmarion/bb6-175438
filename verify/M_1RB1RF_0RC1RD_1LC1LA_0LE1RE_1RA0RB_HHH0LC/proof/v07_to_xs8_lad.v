(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn
 e48_to_e88_norm e51_to_e111_item e51_to_e93_frz e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res e93_to_e612_life e98_to_e240_wake.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v07_cell.
Import Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e88_dec lin3e51_blife
 lin3e90_dig lin3e90_inv lin3e90_v1 lin3e90_endd lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e17_val lin3e82_word lin3e51_wake
 lin3e51_wakef lin3e93_frz lin3e93_sweep lin3e107_frzv List Arith NArith ZArith Bool lin3e107_cfold lin3e126_frz2 lin3e126_foldz lin3e133_frzb
 ListNotations.
Local Open Scope nat_scope.
Definition vfrzE (s : sst) (p : nat) (g2 : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) => if Nat.even (bres Iv) then (if bchkG p g2 then frz2F Hd q Iv (p - 1) else None) else None
  | _ => None
  end.
(* the step of an even residue from the wake WT alone *)
Theorem wake_step Hd q Iv X0 Y Far Beh obj Mo Mb s1 : (forall r, obj r = Mo *> r) -> (forall r, Beh r = Mb *> r) -> (forall r, obj r = fzV Y (Far r)) ->
  (forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
    cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) (Far r)) -[tm]->+ cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(N.to_nat X0 - 3) *> Beh r)) ->
  Nat.even (bres Iv) = true -> wakeF Hd q Iv X0 = Some s1 ->
  forall W G, Rep (K1, Hd, q, Iv) W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgK K1 Hd W l n ([S0]^^(N.to_nat G) *> obj r) -[tm]->* cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> Beh r) /\
  n' + clS s1 W' + N.to_nat G' + length Mb = n + cl K1 Hd W + N.to_nat G + length Mo.
Proof.
  intros EO EB EZ WT CE HV. assert (BL : bres Iv < 4) by (unfold bres; lia).
  assert (B02 : bres Iv = 0 \/ bres Iv = 2).
  { destruct (bres Iv) as [|[|[|[|b]]]]; [left; reflexivity|discriminate CE|right; reflexivity|discriminate CE|lia]. }
  destruct B02 as [CO|CO]; refine (wake_core Hd q Iv X0 obj Beh Mo Mb s1 EO EB _ _ HV); rewrite CO.
  - intros X A B C D. destruct (frozen_t1_g0_law_nilN _ Y Far Beh WT X A ltac:(lia) C D) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    exists Z, kk, c. repeat (split; [first [assumption|lia]|]). intros l n r. rewrite EZ. apply RL.
  - intros h X A0 A B C D. destruct (frozen_t1_g0_law_hdN _ Y Far Beh WT h X A0 A B C D) as (h' & Z & kk & c & A6 & A1 & A2 & A3 & A4 & A5 & RL).
    exists h', Z, kk, c. repeat (split; [first [assumption|lia]|]). intros l n r. rewrite EZ. apply RL.
  - intros X A B C D. destruct (frozen_t1_g2_law_nilN _ Y Far Beh WT X A ltac:(lia) C D) as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    exists Z, kk, c. repeat (split; [first [assumption|lia]|]). intros l n r. rewrite EZ. apply RL.
  - intros h X A0 A B C D. destruct (frozen_t1_g2_law_hdN _ Y Far Beh WT h X A0 A B C D) as (h' & Z & kk & c & A6 & A1 & A2 & A3 & A4 & A5 & RL).
    exists h', Z, kk, c. repeat (split; [first [assumption|lia]|]). intros l n r. rewrite EZ. apply RL.
Qed.
Theorem vfrzE_ok s p g2 s1 : vfrzE s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (p - 1))) (Db *> [S0]^^(N.to_nat (g2 - bneedG p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (p - 1) (N.to_nat (g2 - bneedG p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrzE in HV. destruct k; try discriminate HV.
  destruct (Nat.even (bres Iv)) eqn:CE; [|discriminate]. destruct (bchkG p g2) eqn:CB; [|discriminate].
  destruct (bchkG_ok p g2 CB) as (Hp & Hg2 & _ & Y & EY & EF & HN).
  assert (Eg : N.to_nat g2 = N.to_nat (bneedG p) + N.to_nat (g2 - bneedG p)) by lia.
  rewrite dts_dtsN, Eg. set (g := N.to_nat (g2 - bneedG p)) in *. set (Nb := N.to_nat (bneedG p)) in *.
  refine (wake_step Hd q Iv (6 * LpN (p - 1)) Y (fun r => [S0]^^(Nb + g) *> r) (fun r => fbehind (p - 1) g r) (fun r => fzB p ([S0]^^(Nb + g) *> r)) _ _ s1
    (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L (p - 1) g r) _ _ CE HV W G HR).
  - intro r. unfold fzB, fzV. rewrite EF. reflexivity.
  - replace (N.to_nat (6 * LpN (p - 1))) with (6 * Lp (p - 1)) by (rewrite LpN_eq; lia). exact (wake_touch (p - 1) Y ltac:(lia) EY Nb g HN).
Qed.
End lin3v07_cell.

Module lin3w58_life.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_val lin3e17_any lin3e82_word lin3e51_wakef lin3e93_frz
 lin3e93_sweep lin3e107_cons lin3e107_cfold lin3e136_frz lin3e98_frz0.
Lemma ew_blk q rho : rho < Lp q -> (Ew (blk q rho) + Z.of_N (cellsW (blk q rho)) + 2 * Z.of_nat q = 3 * Z.of_nat rho)%Z.
Proof.
  intro H. assert (HN : (N.of_nat rho < LpN q)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk q rho)) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E3.
  rewrite Ew_Ev, blk_len in E3. rewrite <- blkN_eq in E3 at 1. rewrite idx_blkN in E3 by exact HN. lia.
Qed.
Lemma tlen_dts P : 1 <= P -> tlenN (dtsN P) = 4 * P + 2 * Lp P - 2.
Proof.
  induction P as [|P IH]; intro H; [lia|]. destruct P as [|P]; [reflexivity|].
  specialize (IH ltac:(lia)). remember (S P) as Q. cbn [dtsN tlenN Lp]. rewrite IH, lin3e0_fastphi.LpF_eq, LpN_eq.
  pose proof (Lp_pos Q). lia.
Qed.
Lemma word_cells P g : 1 <= P -> length (fzBL P (Nfz P + g)) = length (fbL P g) + 6 * Lp P + 6.
Proof.
  intro H. rewrite fbL_len, (tlen_dts P H). unfold fzBL. rewrite !length_app, len_p1, len_p1, flat_len.
  pose proof (frz_room0 P) as R. pose proof (Lp_pos P). cbn [rl rtl] in *. lia.
Qed.
Definition polyL (q : nat) : nat := 4 * (mf q + 1) + 12 * q + 12.
End lin3w58_life.

Module lin3w58_desc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife
 lin3e51_wake lin3e51_wakef lin3e51_vb lin3e90_dig lin3e93_frz lin3e93_sweep lin3s3_fdesc lin3e136_gap lin3e136_frz lin3e98_frz0 lin3w58_life
 lin3e15_psi lin3e17_val lin3e17_any lin3e107_cons lin3e107_cfold.
Definition bandE (q e : nat) : Prop :=
  polyL q + 12 * q <= 2 * e /\ (e + 12 <= 3 * Lp q \/ (3 * Lp q + 5 * q <= e /\ e + 11 <= 6 * Lp q)) /\ e mod 4 = 3.
Definition gapYn (q P1 e : nat) : Z := (Z.of_nat (6 * Lp P1) - 2 * Z.of_nat e - 18 - 2 * Z.of_nat q - cwx (S q))%Z.
Definition tbeh (q P1 e g : nat) (r : side) : side :=
  mk6 *> [S0]^^(3 * e + 20) *> fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r).
Lemma Lp_mod4 q : 1 <= q -> exists a, Lp q = 4 * a + 1.
Proof. destruct q as [|q]; intro H; [lia|]. exists (Lp q). reflexivity. Qed.
Lemma cellsW_ub w : (N.to_nat (cellsW w) <= 3 * length w).
Proof.
  pose proof (rl_regP [] w eq_refl) as R. unfold regP in R. rewrite rl_enc in R. cbn [app length dsum hc] in R.
  rewrite lin3d14_kappa.dsum_app, length_app, lin3d14_kappa.dg_len' in R. cbn [dsum length] in R. pose proof (dsum_dg_le w). lia.
Qed.
Lemma cwx_ub q : (0 <= cwx q <= 3 * Z.of_nat q)%Z.
Proof. unfold cwx. pose proof (cellsW_ub (blk q (Lp q - 1))) as H. rewrite blk_len in H. lia. Qed.
(* the short life for every odd e; the register refreezes at residue 1 or 3 *)
Definition bandR (q e : nat) : Prop :=
  polyL q + 12 * q <= 2 * e /\ (e + 12 <= 3 * Lp q \/ (3 * Lp q + 5 * q <= e /\ e + 11 <= 6 * Lp q)) /\ e mod 2 = 1.
Lemma bandE_R q e : bandE q e -> bandR q e.
Proof. intros (A & B & C). split; [exact A|]. split; [exact B|]. pose proof (Nat.div_mod_eq e 4). pose proof (Nat.div_mod_eq e 2). pose proof (Nat.mod_upper_bound e 2 ltac:(lia)). lia. Qed.
Lemma bandR_res q e : bandR q e -> e mod 4 = 1 \/ e mod 4 = 3.
Proof. intros (_ & _ & C). pose proof (Nat.div_mod_eq e 4). pose proof (Nat.div_mod_eq e 2). pose proof (Nat.mod_upper_bound e 4 ltac:(lia)). lia. Qed.
Lemma frozen_odd P1 g h X b : 1 <= P1 -> b = 1 \/ b = 3 -> h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 14 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp P1 ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - Z.of_nat b) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^b *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp P1 - c) *> fbehind P1 g r).
Proof.
  intros HP Hb Hh HE HS HR. destruct Hb as [->| ->].
  - exact (frozen_tE_g1_law_hd P1 HP (Nfz P1) g (frz_room0 P1) h X Hh ltac:(lia) HS HR).
  - exact (frozen_tE_g3_law_hd P1 HP (Nfz P1) g (frz_room0 P1) h X Hh HE ltac:(lia) HR).
Qed.
Theorem wake_refreezeR h q Iv W G P1 g : 2 <= q -> 1 <= P1 -> Rep (KE, [h], q, Iv) W G -> bres Iv = 1 \/ bres Iv = 3 ->
  let L := lval [h] q Iv in let F := (-2 * Iv - 4 + 8 * p4 q)%Z in let I1 := (F - Z.of_nat (6 * Lp P1))%Z in
  (8 <= L)%Z -> (2 * L + Z.of_nat (polyL q) + 2 <= 8 * p4 q * (Z.of_nat h + 1))%Z ->
  polyL q + 12 * S q <= 6 * Lp P1 -> (Z.of_nat (polyL q + 12 * S q) <= F)%Z -> (0 <= gfrz (S q) I1)%Z ->
  forall l K n r, exists Zc,
    cfgK KE [h] W (ls l K) n ([S0]^^(N.to_nat G) *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB q ([S0]^^(Z.to_nat (gfrz (S q) I1)) *> fbehind P1 g r)) /\
    (Z.of_nat Zc = Z.of_nat (n + cl KE [h] W + N.to_nat G) + F - 4 * Z.of_nat q - 2)%Z.
Proof.
  intros Hq HP HR HB L F I1 HL HU HM HF HY l K n r.
  assert (Hh : h <= 1) by (destruct HR as (_ & _ & HH & _); cbn [hok] in HH; apply Nat.leb_le; exact HH).
  destruct (landingC KE [h] q Iv W G HR ltac:(unfold L in HL; lia)) as (X & HXne & LX & EX & EL & R). fold L in EL.
  unfold polyL in *. rewrite ?p4_eq in *.
  destruct (frozen_odd P1 g h X (bres Iv) HP HB Hh ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
    as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
  rewrite LX in *.
  assert (HR1 : Rep (KE, [], S q, I1) Z (N.of_nat (6 * Lp P1 - c))).
  { split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|]. unfold I1, F in *. rewrite ?p4_eq in *. lia. }
  destruct (R (ls l K) n (fzB P1 ([S0]^^(Nfz P1 + g) *> r))) as (n' & R' & Q').
  destruct (freeze_P KE (S q) I1 Z (N.of_nat (6 * Lp P1 - c)) ltac:(discriminate) ltac:(clear - Hq;lia) HR1
              ltac:(unfold I1; (clear - A5 F HF HM Hq;lia)) ltac:(clear - A5 HM Hq;lia) HY l K (3 * kk + n') (fbehind P1 g r)) as (Zc & RF & QF).
  assert (RC : forall l0 r0, cfgK KE [h] X l0 n' (([S0]^^(bres Iv) ++ fzBL P1 (Nfz P1 + g)) *> r0) -[tm]->*
                             cfgK KE [] Z l0 (3 * kk + n') (([S0]^^(6 * Lp P1 - c) ++ fbL P1 g) *> r0)).
  { intros l0 r0. rewrite !Str_app_assoc, <- fzB_L, <- fbehind_L. apply RL. }
  apply conserve_K in RC. rewrite !length_app, !len_p1, (word_cells P1 g HP) in RC.
  exists Zc. split.
  - eapply evstep_trans; [exact R'|]. eapply evstep_trans; [apply RL|].
    rewrite Nat2N.id in RF. replace (S q - 1) with q in RF by lia. apply progress_evstep. exact RF.
  - rewrite QF. cbn [kT tlen tc length]. unfold I1. cbn [tlen tc length kT] in *. change Sym with sym in *. clear - A5 F HM Hq Q' RC;lia.
Qed.
Theorem small_lifeR q P1 e r1 g : 2 <= q -> q + 1 <= P1 -> bandR q e ->
  r1 + clO q (2 * Lp q - 2) = e + 4 * q + 9 ->
  forall l K r,
    cfgR (ls l K) 2 (enc (phiO q (2 * Lp q - 2))) (tc tE *> [S0]^^r1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    CHr l K (repeat Tp (3 * e + 21)) (fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r)).
Proof.
  intros Hq HP (B1 & B2 & B3) Hr l K r.
  pose proof (Lp_ge5 q ltac:(lia)) as H5. destruct (Lp_mod4 q ltac:(lia)) as (a4 & E4).
  assert (HLP : 4 * Lp q + 1 <= Lp P1).
  { clear -HP. induction HP as [|P HP IH]; [replace (q + 1) with (S q) by lia; cbn [Lp]; lia|]. cbn [Lp]. lia. }
  pose proof (cwx_ub (S q)) as CX.
  assert (E0 : enc (phiO q (2 * Lp q - 2)) = regP [0] (blk q (Lp q - 3))).
  { unfold phiO. replace (2 * Lp q - 2 =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (2 * Lp q - 2 <=? Lp q) with false by (symmetry; apply Nat.leb_gt; lia).
    replace (2 * Lp q - 2 - Lp q - 1) with (Lp q - 3) by lia. reflexivity. }
  assert (E1 : enc (phiO q (Lp q)) = regP [1] (blk q (Lp q - 1))).
  { unfold phiO. replace (Lp q =? 0) with false by (symmetry; apply Nat.eqb_neq; lia).
    rewrite Nat.leb_refl. reflexivity. }
  pose proof (ew_blk q (Lp q - 3) ltac:(lia)) as W0. pose proof (ew_blk q (Lp q - 1) ltac:(lia)) as W1.
  pose proof (rl_regP [0] (blk q (Lp q - 3)) eq_refl) as C0. pose proof (rl_regP [1] (blk q (Lp q - 1)) eq_refl) as C1.
  rewrite blk_len in C0, C1. cbn [hc] in C0, C1.
  pose proof (cellsW_ub (blk q (Lp q - 1))) as U1. rewrite blk_len in U1.
  unfold clO in Hr. rewrite E0, C0 in Hr.
  set (w0 := blk q (Lp q - 3)) in *. set (w1 := blk q (Lp q - 1)) in *.
  set (Iv := (3 * Z.of_nat (Lp q) - 7 - Z.of_nat e)%Z).
  assert (P4 : (p4 (S q) = 3 * Z.of_nat (Lp q) + 1)%Z) by apply p4_Lp.
  assert (P4' : (p4 (S q) = 4 * p4 q)%Z) by (rewrite !p4_eq, Nat2Z.inj_succ, Z.pow_succ_r; lia).
  assert (Eb : bres Iv = e mod 4).
  { unfold bres, Iv. pose proof (Nat.div_mod_eq e 4) as D. pose proof (Nat.mod_upper_bound e 4 ltac:(lia)) as Dm. rewrite E4.
    replace (- (3 * Z.of_nat (4 * a4 + 1) - 7 - Z.of_nat e))%Z with (Z.of_nat (e mod 4) + (Z.of_nat (e / 4) + 1 - 3 * Z.of_nat a4) * 4)%Z by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia. }
  assert (HB : bres Iv = 1 \/ bres Iv = 3) by (rewrite Eb; exact (bandR_res q e (conj B1 (conj B2 B3)))).
  pose proof (Nat.div_mod_eq e 4) as D4. pose proof (Nat.mod_upper_bound e 4 ltac:(lia)) as M4.
  assert (EY : gfrz (S q) (-2 * Iv - 4 + 8 * p4 q - Z.of_nat (6 * Lp P1)) = gapYn q P1 e) by (unfold gfrz, gapYn, Iv; lia).
  destruct B2 as [B2|[B2 B2']].
  -
    assert (HR : Rep (KE, [0], q, Iv) w0 (N.of_nat r1)).
    { split; [intro E; apply (f_equal (@length ps)) in E; unfold w0 in E; rewrite blk_len in E; cbn in E; lia|].
      split; [apply blk_len|]. split; [reflexivity|]. unfold Eh, Iv. cbn [hv]. lia. }
    destruct (wake_refreezeR 0 q Iv w0 (N.of_nat r1) P1 g Hq ltac:(clear - H5 HP Hq U1 w1;lia) HR HB ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; (clear - B2 D4 E4 Eb H5 HB Iv;lia)) ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; (clear - B1 Eb H5 HB Iv P4 P4' U1 w1;lia))
                ltac:(clear - B1 B2 C0 D4 E4 Eb H5 HLP Hr Iv w0;lia) ltac:(unfold Iv; (clear - B1 E4 H5 P4 P4';lia)) ltac:(cbv zeta; rewrite EY; unfold gapYn; (clear - B1 B2 C0 CX D4 E4 Eb H5 HLP Hr Iv w0;lia)) l K 2 r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [0] w0 ltac:(discriminate) eq_refl) in QZ. unfold w0 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + 21) by (unfold Iv in QZ; lia). subst Zc.
    rewrite cfgK_P in R by discriminate. rewrite <- E0 in R. exact R.
  -
    set (F := FO q tE). assert (HF : famOK F) by (left; reflexivity).
    pose proof (usedF_eq F (2 * Lp q - 2) (Lp q - 2) HF ltac:(cbn [maxS F]; lia) ltac:(lia)) as U.
    replace (2 * Lp q - 2 - (Lp q - 2)) with (Lp q) in U by lia.
    unfold cellsF, encF in U. cbn [F phiF fst snd tlen tc length] in U. rewrite E0, E1, C0, C1 in U.
    set (u := usedF F (2 * Lp q - 2) (Lp q - 2)) in *.
    assert (HR : Rep (KE, [1], q, Iv) w1 (N.of_nat (r1 - u))).
    { split; [intro E; apply (f_equal (@length ps)) in E; unfold w1 in E; rewrite blk_len in E; cbn in E; lia|].
      split; [apply blk_len|]. split; [reflexivity|]. unfold Eh, Iv. replace (length w1) with q by (symmetry; apply blk_len). rewrite <- p4_eq, P4. cbn [hv]. lia. }
    destruct (phi_jump F (2 * Lp q - 2) (Lp q - 2) (r1 - u) (ls l K) 2 (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) HF ltac:(cbn [maxS F]; (clear - B2 B2' D4 E4 Eb H5 Hq Iv;lia)) ltac:(clear - B2 B2' D4 E4 Eb H5 Hq Iv;lia))
      as (t & _ & RJ).
    replace (2 * Lp q - 2 - (Lp q - 2)) with (Lp q) in RJ by (clear - B2 B2' D4 E4 Eb H5 Hq Iv P4 P4';lia). cbn [F phiF fst snd] in RJ. fold u in RJ.
    replace (u + (r1 - u)) with r1 in RJ by lia. rewrite E1 in RJ.
    destruct (wake_refreezeR 1 q Iv w1 (N.of_nat (r1 - u)) P1 g Hq ltac:(clear - H5 HP Hq;lia) HR HB ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; (clear - B2' D4 E4 Eb H5 HB Iv P4 P4';lia)) ltac:(unfold lval; cbn [hv]; rewrite Eb; unfold Iv; (clear - B1 Eb H5 HB Hq Iv P4 P4' U1 w1;lia))
                ltac:(clear - B1 B2' C0 D4 E4 Eb H5 HLP Hr Iv U U1 u w0 w1;lia) ltac:(unfold Iv; (clear - B1 E4 H5 P4 P4';lia)) ltac:(cbv zeta; rewrite EY; unfold gapYn; (clear - B1 B2 B2' CX D4 E4 Eb H5 HLP Hr Iv w0;lia)) l K (3 * (Lp q - 2) + 2) r) as (Zc & R & QZ).
    cbv zeta in R. rewrite EY in R. rewrite Nat2N.id in R, QZ.
    rewrite (cl_P KE [1] w1 ltac:(discriminate) eq_refl) in QZ. unfold w1 in QZ at 1. rewrite blk_len in QZ. cbn [hc kT tlen tc length] in QZ.
    assert (EZ : Zc = 3 * e + 21) by (unfold Iv in QZ; lia). subst Zc.
    rewrite cfgK_P in R by discriminate.
    eapply evstep_trans; [exact (without_counter _ _ _ _ RJ)|exact R].
Qed.
Section Tight.
Variables (q P1 : nat) (Y : list rt).
Hypothesis Hq : 2 <= q.
Hypothesis HP : q + 1 <= P1.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO (S q) (2 * Lp (S q) - 2)).
Variables e g1 g : nat.
Hypothesis HE : bandE q e.
Hypothesis Hg1 : g1 + rl (Tp :: T1 :: Y) = e + 6 * Lp (S q) + 4 * q + 15.
Lemma life_walkT D l m r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(6 * Lp (S q) - 3) *> tbeh q P1 e g r).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  pose proof (Lp_ge5 (S q) ltac:(lia)) as HL. pose proof (Lp_ge5 q ltac:(lia)) as HL1.
  destruct (conjO (S q) (2 * Lp (S q) - 2) tE (or_introl eq_refl) ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp (S q) - 2 - 1) with (2 * Lp (S q) - 3) in Hc0 by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C0. cbn [tlen tc length] in C0. rewrite <- EY in C0, Hc0.
  destruct (conjO q (2 * Lp q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c1 Hc1].
  replace (2 * Lp q - 1 - 1) with (2 * Lp q - 2) in Hc1 by lia.
  assert (Hc1' : roundT (enc (phiO (S q - 1) (2 * Lp (S q - 1) - 1))) tE = Some (enc (phiO (S q - 1) (2 * Lp (S q - 1) - 2)), tE, c1))
    by (replace (S q - 1) with q by lia; exact Hc1).
  pose proof (level_cost_s (S q) (2 * Lp (S q) - 3) c1 ltac:(lia) ltac:(lia) Hc1') as LC.
  replace (S q - 1) with q in LC by lia.
  pose proof (clO_le q (2 * Lp q - 2)) as BD. pose proof (Lp_ge q) as HG.
  set (b := usedF (FO (S q) tE) (2 * Lp (S q) - 3) (2 * Lp (S q) - 3) + usedEnd (FO (S q) tE) + c1) in *.
  assert (PB : 9 * q + 13 <= e).
  { destruct HE as (B1 & _). unfold polyL in B1. assert (5 * q + 8 <= mf q) by (unfold mf; nia). lia. }
  set (r1 := e + 4 * q + 9 - clO q (2 * Lp q - 2)).
  assert (Hr1 : r1 + clO q (2 * Lp q - 2) = e + 4 * q + 9) by (unfold r1; lia).
  unfold clO in LC at 1.
  assert (EN : g1 = c0 + (b + r1)) by lia.
  eapply evstep_trans; [apply wake1_r|].
  rewrite EN, (zeros_add c0 (b + r1)).
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (stk D)) 2) Y tE _ tE c0 _ Hc0)|].
  destruct (fstep (S q) tE (2 * Lp (S q) - 3) 2 (b + r1) (ls (base l m) (stk D)) (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) _ _ c1
              (or_introl eq_refl) ltac:(lia) ltac:(lia) Hc1' ltac:(fold b; lia)) as (_ & _ & R1).
  fold b in R1. replace (S q - 1) with q in R1 by lia. replace (b + r1 - b) with r1 in R1 by lia.
  eapply evstep_trans; [exact R1|].
  rewrite <- lin3d26_debris.ls_app'.
  eapply evstep_trans; [exact (small_lifeR q P1 e r1 g Hq HP (bandE_R q e HE) Hr1 (base l m) _ r)|].
  replace (6 + 3 * (2 * Lp (S q) - 3) + 2) with (S (S (S (6 * Lp (S q) - 4)))) by lia.
  replace (3 * e + 21) with (S (3 * e + 20)) by lia.
  assert (HW : walk ([2; S (S (S (6 * Lp (S q) - 4)))] ++ stk D) (repeat Tp (S (3 * e + 20))) =
               Some (enc (inc_head D) ++ repeat Tp (6 * Lp (S q) - 4) ++ T1 :: T0 :: repeat Tp (3 * e + 20))).
  { cbn [app walk nz andb Nat.leb repeat]. unfold wstep. cbn [Nat.sub repeat app tl0 nz andb Nat.leb walk].
    rewrite walk_stk by (try exact HD; reflexivity). cbn [tl0 repeat app]. reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_repP. cbn [rs rc].
  rewrite <- (app_nil_r (repeat Tp (3 * e + 20))), rs_repP. cbn [rs].
  unfold tbeh.
  change ([S0; S1; S1; S1] *> [S1; S1; S1] *> ?x) with (S0 >> mk6 *> x).
  rewrite zeros_S. replace (S (6 * Lp (S q) - 4)) with (6 * Lp (S q) - 3) by lia. apply evstep_refl.
Qed.
Lemma wake_touchT D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp (S q) - 3) *> tbeh q P1 e g r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (life_walkT (1 :: rev K3) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End Tight.
End lin3w58_desc.

Module lin3w58_cell.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec
 lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_sweep lin3e107_frzv
 lin3v07_cell lin3e107_cfold lin3e126_frz2 lin3e126_foldz lin3e133_frzb lin3e98_frz0 lin3w58_desc.
Definition tfarL (p g1 P1 g : nat) : list sym := fzBL p g1 ++ fzBL P1 (Nfz P1 + g).
Lemma tfar_L p g1 P1 g r : fzB p ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) = tfarL p g1 P1 g *> r.
Proof. unfold tfarL. rewrite Str_app_assoc, <- (fzB_L P1), <- fzB_L. reflexivity. Qed.
Definition tbehL (q P1 e g : nat) : list sym := mk6 ++ [S0]^^(3 * e + 20) ++ fzBL q (Z.to_nat (gapYn q P1 e)) ++ fbL P1 g.
Lemma tbeh_L q P1 e g r : tbeh q P1 e g r = tbehL q P1 e g *> r.
Proof. unfold tbehL, tbeh. rewrite !Str_app_assoc, <- fbehind_L, <- fzB_L. reflexivity. Qed.
Definition vwakeT (s : sst) (p : nat) : option sst :=
  match s with (K1, Hd, q, Iv) => if Nat.even (bres Iv) then frz2F Hd q Iv (p - 1) else None | _ => None end.
Theorem vwakeT_ok s p e g1 g s1 : 4 <= p -> vwakeT s p = Some s1 -> bandE (p - 2) e ->
  (N.of_nat g1 + 8 * LpN (p - 2) = N.of_nat e + bneedG p)%N ->
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^g1 *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r))) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> tbeh (p - 2) (p + 1) e g r) /\
  n' + clS s1 W' + N.to_nat G' + length (tbehL (p - 2) (p + 1) e g) = n + clS s W + N.to_nat G + length (tfarL p g1 (p + 1) g).
Proof.
  intros Hp4 HV HE Eg W G HR. destruct s as [[[k Hd] q] Iv]. unfold vwakeT in HV. destruct k; try discriminate HV.
  destruct (Nat.even (bres Iv)) eqn:CE; [|discriminate].
  destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  assert (HN : N.to_nat (bneedG p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9).
  { pose proof (fzcl_eq p) as EC. rewrite EF in EC. cbn [rl rtl] in EC.
    pose proof (clO_le (p - 1) (2 * Lp (p - 1) - 2)) as BD. unfold clO in BD. rewrite <- EY in BD. cbn [rl rtl] in BD.
    pose proof (Lp_ge (p - 1)). unfold bneedG. rewrite lin3e0_fastphi.LpF_eq, LpN_eq. cbn [rl rtl]. lia. }
  assert (E1 : S (p - 2) = p - 1) by lia.
  assert (ELp : Lp (p - 1) = 4 * Lp (p - 2) + 1) by (rewrite <- E1; reflexivity).
  rewrite LpN_eq in Eg.
  assert (WT : forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
     cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r))) -[tm]->+
     cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp (p - 1) - 3) *> tbeh (p - 2) (p + 1) e g r)).
  { intros D K3 l n r HS. rewrite <- E1. apply (wake_touchT (p - 2) (p + 1) Y ltac:(lia) ltac:(lia)); [rewrite E1; exact EY|exact HE| |exact HS].
    rewrite E1. lia. }
  refine (wake_step Hd q Iv (6 * LpN (p - 1)) Y (fun r => [S0]^^g1 *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r)) (fun r => tbeh (p - 2) (p + 1) e g r)
    (fun r => fzB p ([S0]^^g1 *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r))) _ _ s1 (tfar_L p g1 (p + 1) g) (tbeh_L (p - 2) (p + 1) e g) _ _ CE HV W G HR).
  - intro r. unfold fzB at 1, fzV. rewrite EF. reflexivity.
  - replace (N.to_nat (6 * LpN (p - 1))) with (6 * Lp (p - 1)) by (rewrite LpN_eq; lia). exact WT.
Qed.
End lin3w58_cell.

Module lin3xs8_lad.
(* the descent of the wake with too little room, small register at any level q; i = number of levels finished above it (i = 0 is lin3w58_desc). *)
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d14_kappa lin3s7_blk lin3e82_word lin3c1_entry lin3e51_blife
 lin3e51_wake lin3e51_wakef lin3e51_vb lin3e90_dig lin3e93_frz lin3e93_sweep lin3s3_fdesc lin3e136_gap lin3e136_frz lin3e98_frz0 lin3w58_life
 lin3w58_desc.
Section Ladder.
Variables (q P1 e g : nat).
Hypothesis Hq : 2 <= q.
Hypothesis HE : bandR q e.
Fixpoint lwt (i : nat) : list rt := match i with O => repeat Tp (3 * e + 20) | S j => repeat Tp (6 * Lp (q + S j) - 1) ++ T1 :: T0 :: lwt j end.
Definition lend (r : side) : side := fzB q ([S0]^^(Z.to_nat (gapYn q P1 e)) *> fbehind P1 g r).
Fixpoint lbody (i : nat) (r : side) : side := match i with O => [S0]^^(3 * e + 20) *> lend r | S j => [S0]^^(6 * Lp (q + S j)) *> mk6 *> lbody j r end.
Definition lbeh (i : nat) (r : side) : side := mk6 *> lbody i r.
Lemma rs_lwt i r : rs (lwt i) (lend r) = lbody i r.
Proof.
  induction i as [|i IH]; cbn [lwt lbody].
  - rewrite <- (app_nil_r (repeat Tp (3 * e + 20))), rs_repP. reflexivity.
  - rewrite rs_repP. cbn [rs]. rewrite IH. cbn [rc]. change ([S0; S1; S1; S1] *> [S1; S1; S1] *> ?x) with (S0 >> mk6 *> x). rewrite zeros_S.
    pose proof (Lp_ge (q + S i)). replace (S (6 * Lp (q + S i) - 1)) with (6 * Lp (q + S i)) by lia. reflexivity.
Qed.
Definition E (i : nat) : nat := e + 8 * Lp (q + i) - 8 * Lp q.
Lemma grow_i i : 8 * Lp q + 5 * i <= 8 * Lp (q + i).
Proof. induction i as [|i IH]; [replace (q + 0) with q by lia; lia|]. replace (q + S i) with (S (q + i)) by lia. cbn [Lp]. lia. Qed.
Lemma room_e i : 9 * (q + i) + 13 <= E i + 4 * (q + i) + 9.
Proof.
  destruct HE as (B1 & _). unfold polyL in B1. assert (5 * q + 8 <= mf q) by (unfold mf; nia). pose proof (grow_i i). unfold E. lia.
Qed.
Lemma walk2 m W : walk [2; S (S (S m))] (Tp :: W) = Some (repeat Tp (S m) ++ T1 :: T0 :: W).
Proof. cbn. reflexivity. Qed.
Lemma deep_life i : forall r1, q + i + 1 <= P1 -> r1 + clO (q + i) (2 * Lp (q + i) - 2) = E i + 4 * (q + i) + 9 ->
  forall l K r,
    cfgR (ls l K) 2 (enc (phiO (q + i) (2 * Lp (q + i) - 2))) (tc tE *> [S0]^^r1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r)) -[tm]->*
    CHr l K (Tp :: lwt i) (lend r).
Proof.
  induction i as [|i IH]; intros r1 HP Hr l K r.
  - rewrite Nat.add_0_r in *. unfold E in Hr. rewrite Nat.add_0_r in Hr.
    pose proof (small_lifeR q P1 e r1 g Hq HP HE ltac:(lia) l K r) as S0'.
    replace (3 * e + 21) with (S (3 * e + 20)) in S0' by lia. exact S0'.
  - set (Q := q + i) in *. replace (q + S i) with (S Q) in * by (unfold Q; lia).
    pose proof (Lp_ge5 (S Q) ltac:(lia)) as HL. pose proof (Lp_ge5 Q ltac:(unfold Q; lia)) as HL1.
    destruct (conjO Q (2 * Lp Q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c1 Hc1].
    replace (2 * Lp Q - 1 - 1) with (2 * Lp Q - 2) in Hc1 by lia.
    assert (Hc1' : roundT (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 1))) tE = Some (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 2)), tE, c1))
      by (replace (S Q - 1) with Q by lia; exact Hc1).
    pose proof (level_cost (S Q) c1 ltac:(unfold Q; lia) Hc1') as LC. replace (S Q - 1) with Q in LC by lia.
    pose proof (clO_le Q (2 * Lp Q - 2)) as BD. pose proof (room_e i) as RE. fold Q in RE.
    assert (EE : E (S i) = E i + 6 * Lp (S Q) + 2).
    { unfold E. replace (q + S i) with (S Q) by (unfold Q; lia). fold Q. pose proof (grow_i i) as G1. fold Q in G1. cbn [Lp]. lia. }
    set (b := usedF (FO (S Q) tE) (2 * Lp (S Q) - 2) (2 * Lp (S Q) - 2) + usedEnd (FO (S Q) tE) + c1) in *.
    assert (Hb : b <= r1) by lia.
    destruct (fstep (S Q) tE (2 * Lp (S Q) - 2) 2 r1 (ls l K) (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) _ _ c1
              (or_introl eq_refl) ltac:(unfold Q; lia) ltac:(lia) Hc1' ltac:(fold b; exact Hb)) as (_ & _ & R1).
    fold b in R1. replace (S Q - 1) with Q in R1 by lia.
    eapply evstep_trans; [exact R1|].
    eapply evstep_trans; [exact (IH (r1 - b) ltac:(lia) ltac:(lia) (ls l K) _ r)|].
    replace (6 + 3 * (2 * Lp (S Q) - 2) + 2) with (S (S (S (6 * Lp (S Q) - 1)))) by lia.
    eapply evstep_trans; [exact (walk_soundr _ _ _ (ls l K) _ (walk2 _ _) (ex_intro _ _ (or_intror eq_refl)))|].
    replace (repeat Tp (S (6 * Lp (S Q) - 1)) ++ T1 :: T0 :: lwt i) with (Tp :: lwt (S i)).
    + unfold CHr. cbn [ls]. apply evstep_refl.
    + cbn [lwt]. replace (q + S i) with (S Q) by (unfold Q; lia). reflexivity.
Qed.
Variable i : nat.
Local Notation Q := (q + i).
Variable Y : list rt.
Hypothesis HP : Q + 1 <= P1.
Hypothesis EY : Tp :: T1 :: Y = enc (phiO (S Q) (2 * Lp (S Q) - 2)).
Variable g1 : nat.
Hypothesis Hg1 : g1 + rl (Tp :: T1 :: Y) = E i + 6 * Lp (S Q) + 4 * Q + 15.
Lemma room_i : 9 * Q + 13 <= E i + 4 * Q + 9. Proof. exact (room_e i). Qed.
Lemma life_walkL D l m r : D <> [] ->
  CBr (base l m) (stk (D ++ [0])) [] ([S1] *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->*
  cfgR l m (enc (inc_head D)) ([S0]^^(6 * Lp (S Q) - 3) *> lbeh i r).
Proof.
  intro HD. rewrite stk_snoc. change (0 + 2) with 2.
  pose proof (Lp_ge5 (S Q) ltac:(lia)) as HL. pose proof (Lp_ge5 Q ltac:(lia)) as HL1.
  destruct (conjO (S Q) (2 * Lp (S Q) - 2) tE (or_introl eq_refl) ltac:(lia)) as [c0 Hc0].
  replace (2 * Lp (S Q) - 2 - 1) with (2 * Lp (S Q) - 3) in Hc0 by lia.
  pose proof (roundT_cells _ _ _ _ _ Hc0) as C0. cbn [tlen tc length] in C0. rewrite <- EY in C0, Hc0.
  destruct (conjO Q (2 * Lp Q - 1) tE (or_introl eq_refl) ltac:(lia)) as [c1 Hc1].
  replace (2 * Lp Q - 1 - 1) with (2 * Lp Q - 2) in Hc1 by lia.
  assert (Hc1' : roundT (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 1))) tE = Some (enc (phiO (S Q - 1) (2 * Lp (S Q - 1) - 2)), tE, c1))
    by (replace (S Q - 1) with Q by lia; exact Hc1).
  pose proof (level_cost_s (S Q) (2 * Lp (S Q) - 3) c1 ltac:(lia) ltac:(lia) Hc1') as LC.
  replace (S Q - 1) with Q in LC by lia.
  pose proof (clO_le Q (2 * Lp Q - 2)) as BD. pose proof (Lp_ge Q) as HG.
  set (b := usedF (FO (S Q) tE) (2 * Lp (S Q) - 3) (2 * Lp (S Q) - 3) + usedEnd (FO (S Q) tE) + c1) in *.
  pose proof room_i as PB.
  set (r1 := E i + 4 * Q + 9 - clO Q (2 * Lp Q - 2)).
  assert (Hr1 : r1 + clO Q (2 * Lp Q - 2) = E i + 4 * Q + 9) by (unfold r1; lia).
  unfold clO in LC at 1.
  assert (EN : g1 = c0 + (b + r1)) by lia.
  eapply evstep_trans; [apply wake1_r|].
  rewrite EN, (zeros_add c0 (b + r1)).
  eapply evstep_trans; [exact (after_gadget (base (ls (base l m) (stk D)) 2) Y tE _ tE c0 _ Hc0)|].
  destruct (fstep (S Q) tE (2 * Lp (S Q) - 3) 2 (b + r1) (ls (base l m) (stk D)) (fzB P1 ([S0]^^(Nfz P1 + g) *> r)) _ _ c1
              (or_introl eq_refl) ltac:(lia) ltac:(lia) Hc1' ltac:(fold b; lia)) as (_ & _ & R1).
  fold b in R1. replace (S Q - 1) with Q in R1 by lia. replace (b + r1 - b) with r1 in R1 by lia.
  eapply evstep_trans; [exact R1|].
  rewrite <- lin3d26_debris.ls_app'.
  eapply evstep_trans; [exact (deep_life i r1 ltac:(exact HP) Hr1 (base l m) _ r)|].
  replace (6 + 3 * (2 * Lp (S Q) - 3) + 2) with (S (S (S (6 * Lp (S Q) - 4)))) by lia.
  assert (HW : walk ([2; S (S (S (6 * Lp (S Q) - 4)))] ++ stk D) (Tp :: lwt i) =
               Some (enc (inc_head D) ++ repeat Tp (6 * Lp (S Q) - 4) ++ T1 :: T0 :: lwt i)).
  { cbn [app walk nz andb Nat.leb repeat]. unfold wstep. cbn [Nat.sub repeat app tl0 nz andb Nat.leb walk].
    rewrite walk_stk by (try exact HD; reflexivity). cbn [tl0 repeat app]. reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ (base l m) _ HW (ex_intro _ _ (or_intror eq_refl)))|].
  unfold cfgR, CHr. rewrite rs_app, rs_repP. cbn [rs rc].
  cbn [rs]. unfold lbeh. rewrite rs_lwt.
  change ([S0; S1; S1; S1] *> [S1; S1; S1] *> ?x) with (S0 >> mk6 *> x).
  rewrite zeros_S. replace (S (6 * Lp (S Q) - 4)) with (6 * Lp (S Q) - 3) by lia. apply evstep_refl.
Qed.
Lemma wake_touchL D K3 l n r : sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB P1 ([S0]^^(Nfz P1 + g) *> r))) -[tm]->+
  cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp (S Q) - 3) *> lbeh i r).
Proof.
  intro HS. change (enc (2 :: D)) with (Tp :: T1 :: enc D).
  eapply progress_evstep_trans; [apply st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|].
  rewrite stkL_stk. change (1 :: rev (0 :: K3)) with ((1 :: rev K3) ++ [0]).
  eapply evstep_trans; [apply (life_walkL (1 :: rev K3) l (3 + n) r); discriminate|].
  apply evstep_refl.
Qed.
End Ladder.
End lin3xs8_lad.
