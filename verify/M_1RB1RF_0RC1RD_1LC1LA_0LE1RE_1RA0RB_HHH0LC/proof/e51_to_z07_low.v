(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c2_to_c9_glue c3_to_d16_seeds d18_to_d26_hand d20_to_d32_climb d25_to_s5_absorb e0_to_e0_fastphi
 e15_to_e17_bval e17_to_e54_endl e22_aend_to_aend e22_to_e57_ev e35_to_e702_origin e50_to_e54_e3end e54_to_e90_res e9_to_e16_pi m3_to_s6_dd r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e98_train.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e49_te lin3e50_btrain lin3s7_blk lin3s7_cells lin3e15_psi
 lin3e17_word lin3e17_val lin3e17_any lin3e48_abse lin3e82_word lin3e88_norm lin3e88_dec lin3e88_pure lin3e88_law lin3e51_wake lin3e51_wakef
 lin3e51_vseg.
Local Open Scope Z_scope.
Lemma Ew_pb X b : (b <= 2)%N -> Ew (X ++ [pb b]) = 4 * Ew X + 4 - 4 * Z.of_N b.
Proof.
  intro H. rewrite Ew_app. cbn [length]. change (4 ^ Z.of_nat 1) with 4.
  destruct (pb_cases b H) as [[-> ->]|[[-> ->]|[-> ->]]]; cbn; lia.
Qed.
Section TE.
Variable U : list nat.
Hypothesis HU : Forall (fun x => (x <= 1)%nat) U.
Lemma jumpS T (HT : T = tE \/ T = t1) w G : w <> [] -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists X j, length X = length w /\ Ew X = Ew w - Z.of_N G + Z.of_N (G mod 4) /\ ~ In pBp X /\ (okG w -> okG X) /\ (N.of_nat (3 * j) + cellsW X + G mod 4 = cellsW w + G)%N /\
    forall l n rr, cfgR l n (regU U w) (tc T *> [S0]^^(N.to_nat G) *> rr) -[tm]->* cfgR l (3 * j + n) (regU U X) (tc T *> [S0]^^(N.to_nat (G mod 4)) *> rr).
Proof.
  intros Hne H0.
  set (m := N.to_nat (G / 4)).
  destruct (lin3e93_hd0.jump_any false T U m w HU HT Hne ltac:(unfold m; lia)) as (j & E & L & Hb & HK & Q & R).
  exists (itw j w), j. unfold m in *. split; [exact L|]. split; [lia|]. split; [exact Hb|]. split; [exact HK|]. split; [lia|].
  intros l n rr. replace (N.to_nat G) with (4 * N.to_nat (G / 4) + N.to_nat (G mod 4))%nat by lia.
  rewrite zeros_add. exact (R l n _).
Qed.
Lemma markC w G : w <> [] -> (G mod 4 <= 2)%N -> 0 <= Ew w - Z.of_N G + Z.of_N (G mod 4) ->
  exists Z j, length Z = S (length w) /\ Ew Z = 4 * (Ew w - Z.of_N G) + 4 /\
    (N.of_nat (3 * j) + cellsW Z = cellsW w + G)%N /\
    forall l n rr, cfgR l n (regU U w) (tc tE *> [S0]^^(N.to_nat G) *> mk6 *> rr) -[tm]->* cfgR l (3 * j + n) (regU U Z) (tc tE *> rr).
Proof.
  intros Hne Hb H0.
  destruct (jumpS tE (or_introl eq_refl) w G Hne H0) as (X & j & L & E & _ & _ & Q & R).
  exists (X ++ [pb (G mod 4)]), j. split; [rewrite length_app; cbn [length]; lia|].
  split; [rewrite (Ew_pb X _ Hb), E; lia|].
  split; [rewrite (cells_pb X _ Hb); lia|]. intros l n rr.
  pose proof (ident_m U X (G mod 4) l (3 * j + n) rr Hb) as EI. unfold rg in EI. unfold regU. rewrite <- EI. apply R.
Qed.
End TE.
Lemma six_mod4 j : ((6 * lin3e0_fastphi.LpF j) mod 4 = 2)%N.
Proof.
  rewrite lin3e0_fastphi.LpF_eq. destruct j as [|j]; [reflexivity|]. rewrite LpN_S.
  replace (6 * (4 * LpN j + 1))%N with (2 + (6 * LpN j + 1) * 4)%N by lia. rewrite N.Div0.mod_add. reflexivity.
Qed.
Lemma absI_dts_lower p : forall I, 4 ^ Z.of_nat p <= I ->
  I - 4 ^ Z.of_nat p + 1 <= absI I (dtsN p).
Proof.
  induction p as [|p IH]; intros I HI.
  - cbn [dtsN absI]. change (4 ^ Z.of_nat 0) with 1. lia.
  - cbn [dtsN absI]. rewrite p4S in *. pose proof (six_LZ p).
    specialize (IH (4 * I + 4 - Z.of_N (6 * lin3e0_fastphi.LpF p)) ltac:(lia)). lia.
Qed.
(* Read one marker at a time, including the two in Db. The output word
   need not be normalized until a consumer requests its index. *)
Theorem db_train U w G p : hok U = true -> w <> [] -> (G mod 4 <= 2)%N ->
  4 ^ Z.of_nat p <= Ew w - Z.of_N G ->
  exists X k, length X = (length w + p + 2)%nat /\
    Ew X = 16 * absI (Ew w - Z.of_N G) (dtsN p) + 16 /\
    (N.of_nat (3 * k) + cellsW X = cellsW w + G + sumN (dtsN p) + 1)%N /\
    forall l n r, cfgR l n (regU U w) ([S0]^^(N.to_nat G) *> trainR (dts p) (Db *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP U X) (tc t1 *> r).
Proof.
  intro HU. apply hok_le in HU. rewrite <- dts_dtsN.
  revert w G. induction p as [|p IH]; intros w G Hne Hb HI.
  - change (4 ^ Z.of_nat 0) with 1 in HI.
    destruct (markC U HU w G Hne Hb ltac:(lia)) as (Y & j & LY & EY & CY & RY).
    destruct (markC U HU Y 1%N ltac:(intro E; rewrite E in LY; discriminate) ltac:(cbn; lia) ltac:(lia))
      as (X & k & LX & EX & CX & RX).
    exists X, (k + j)%nat. cbn [dtsN absI sumN]. split; [lia|]. split; [lia|]. split; [lia|].
    intros l n r. eapply evstep_trans; [exact (RY l n ([S0]^^1 *> mk6 *> tc t1 *> r))|].
    replace (3 * (k + j) + n)%nat with (3 * k + (3 * j + n))%nat by lia. exact (RX l _ (tc t1 *> r)).
  - rewrite p4S in HI. pose proof (six_LZ p) as E6.
    destruct (markC U HU w G Hne Hb ltac:(lia)) as (Y & j & LY & EY & CY & RY).
    destruct (IH Y (6 * lin3e0_fastphi.LpF p)%N ltac:(intro E; rewrite E in LY; discriminate) ltac:(rewrite six_mod4; lia) ltac:(lia))
      as (X & k & LX & EX & CX & RX).
    exists X, (k + j)%nat. cbn [dtsN absI sumN map trainR]. split; [lia|].
    split; [rewrite EX, EY; reflexivity|]. split; [lia|].
    intros l n r. eapply evstep_trans; [apply RY|].
    replace (3 * (k + j) + n)%nat with (3 * k + (3 * j + n))%nat by lia. apply RX.
Qed.
Theorem dead_lawC U w G p : hok U = true -> w <> [] -> (G mod 4 <= 2)%N ->
  4 ^ Z.of_nat p + 12 * Z.of_nat (length w + p + 2) <= Ew w - Z.of_N G ->
  exists Z k ck, okG Z /\ (1 <= idx Z)%N /\ length Z = (length w + p + 2)%nat /\
    Ew Z + Z.of_nat ck = 16 * absI (Ew w - Z.of_N G) (dtsN p) + 16 /\
    (ck <= 12 * (length w + p + 2))%nat /\
    (N.of_nat (3 * k) + cellsW Z = cellsW w + G + sumN (dtsN p) + 1 + N.of_nat ck)%N /\
    forall g, (ck <= g)%nat ->
    forall l n rr, cfgR l n (regP U w) (tc tE *> [S0]^^(N.to_nat G) *> trainR (dts p) (Db *> [S0]^^g *> rr)) -[tm]->*
                   cfgR l (3 * k + n) (regP U Z) (tc t1 *> [S0]^^(g - ck) *> rr).
Proof.
  intros HH Hne HG HI.
  destruct (db_train U w G p HH Hne HG ltac:(lia)) as (W & j & LW & EW & CW & RW).
  pose proof (absI_dts_lower p (Ew w - Z.of_N G) ltac:(lia)).
  destruct (norm_run false t1 U W HH (or_intror eq_refl) ltac:(intro E; rewrite E in LW; cbn in LW; lia) ltac:(lia))
    as (Z & k & ck & A & B & C & D & F & F2 & IC & NR).
  exists Z, (k + j)%nat, ck. split; [exact A|]. split; [exact B|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [lia|]. intros g Hg l n rr. eapply evstep_trans; [exact (RW l n ([S0]^^g *> rr))|].
  replace g with (ck + (g - ck))%nat at 1 by lia. rewrite zeros_add.
  replace (3 * (k + j) + n)%nat with (3 * k + (3 * j + n))%nat by lia. exact (NR l _ _).
Qed.
End lin3e98_train.

Module lin3e60_c0.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d25_comp lin3d25_train lin3d27_death lin3d28_dd lin3d24_leftend
 lin3r20_round lin3s7_blk lin3e15_psi lin3e15_cross lin3e17_val lin3e22_aend lin3e22_fam lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e50_btrain
 lin3e51_blife lin3e51_wake lin3e51_wakef.
Lemma tail_train q r : mk6 *> retS (dstk q) (rs [T0] ([S1] *> r)) = trainR (dts (S q)) (Db *> r).
Proof.
  destruct (result_B q r) as (_ & _ & E). cbn [tl0] in E. rewrite E. reflexivity.
Qed.
Definition dts_dtsN := lin3e51_wakef.dts_dtsN.
Local Open Scope Z_scope.
Lemma Fin_fzB Pb v : Fin v -> Fin (fzB Pb v).
Proof. intro H. unfold fzB. apply (Fin_app (repeat S1 7)). rewrite rs_flat. apply Fin_app. exact H. Qed.
End lin3e60_c0.

Module lin3e98_case.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_any lin3e48_abse lin3e82_word lin3e50_sweep
 lin3e51_wakef lin3e90_mark lin3e98_train lin3e58_eb lin3r20_round lin3c3_marker.
Local Open Scope Z_scope.
Lemma usedFN_E_t1 P s k : (s <= LpN P - 1)%N -> (k <= s)%N -> usedFN (FE P t1) s k = usedFN (FE P tE) s k.
Proof.
  intros Hs Hk. unfold usedFN.
  pose proof (cells_fam (FE P t1) s (or_intror eq_refl) Hs) as A1. pose proof (cells_fam (FE P t1) (s - k) (or_intror eq_refl) ltac:(cbn [maxSN]; lia)) as A2.
  pose proof (cells_fam (FE P tE) s (or_introl eq_refl) Hs) as A3. pose proof (cells_fam (FE P tE) (s - k) (or_introl eq_refl) ltac:(cbn [maxSN]; lia)) as A4.
  cbn [baseF hdF rrF levF isOdd tlen] in A1, A2, A3, A4. lia.
Qed.
Theorem life_val q Z : okG Z -> length Z = q ->
  Z.of_N (usedFN (FE q t1) (idx Z) (idx Z)) = Ew Z + 2 * Z.of_nat q + Z.of_N (gB q 0).
Proof.
  intros Hok HL. destruct (okG_blk Z Hok) as (_ & Hlt & B). rewrite HL in Hlt, B.
  rewrite usedFN_E_t1 by lia. rewrite (lin3e22_aend.psiE_life q (idx Z) Hlt), B, Ew_Ev. reflexivity.
Qed.
Lemma window q : Z.of_N (gB q 0) + Z.of_N (cOvN q) <= 3 * Z.of_nat q + 4.
Proof.
  unfold gB, cOvN. pose proof (lin3e22_aend.cellsW_le3 (blkN q 0)) as H. rewrite blkN_length in H.
  destruct (snd (rnd (blkFast q 0))); lia.
Qed.
Theorem win_law Z G (h : nat) : Z <> [] -> (G mod 4 = 1)%N ->
  let q := length Z in let I := Ew Z - Z.of_N G in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * q + 28 <= h)%nat ->
  exists Z1 k c, okG Z1 /\ (1 <= idx Z1)%N /\ length Z1 = S q /\ Ew Z1 + Z.of_nat c = 4 * I + 28 /\ (c <= 32 * q + 28)%nat /\
    (exists m, c = 4 * m)%nat /\
    forall l n r, cfgR l n (regP [] Z) (tc t1 *> [S0]^^(N.to_nat G) *> mk6 *> [S0]^^h *> r) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z1) (tc t1 *> [S0]^^(h - c) *> r).
Proof.
  intros Hne HG q I H1 H2 Hh.
  destruct (jumpS [] (Forall_nil _) t1 (or_intror eq_refl) Z G Hne ltac:(rewrite HG; fold I; lia)) as (X & j0 & LX & EX & _ & _ & _ & R0).
  rewrite HG in EX, R0. fold I in EX. change (Z.of_N 1) with 1 in EX. change (N.to_nat 1) with 1%nat in R0.
  destruct (marker_t1_g1_law [] X eq_refl ltac:(rewrite LX, EX; fold q; lia) ltac:(rewrite LX, EX; fold q; lia))
    as (Z1 & k1 & c & A1 & A2 & A3 & A4 & A5 & R1).
  rewrite LX in A3, A5. fold q in A3, A5. unfold Eh in A4. cbn [hv] in A4. rewrite EX in A4.
  destruct (lin3e82_step.Ew_4 Z1) as [m1 E1].
  exists Z1, (k1 + j0)%nat, c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [lia|]. split; [exact A5|].
  split; [exists (Z.to_nat (I + 7 - m1)); lia|].
  intros l n r. eapply evstep_trans; [apply R0|].
  assert (ES : [S0]^^h *> r = [S0]^^c *> [S0]^^(h - c) *> r).
  { rewrite <- Str_app_assoc, <- lpow_add. f_equal. f_equal. lia. }
  rewrite ES. replace (3 * (k1 + j0) + n)%nat with (3 * k1 + (3 * j0 + n))%nat by (clear;lia). apply R1.
Qed.
End lin3e98_case.

Module lin3e121_c0.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r19_jump lin3r20_round lin3s7_blk lin3r13_psi
 lin3e9_unit lin3e15_psi lin3e17_val lin3e17_ddj lin3e22_aend lin3e22_fam lin3e23_seq lin3e48_abse lin3e49_te lin3e50_btrain lin3e51_wakef lin3e58_eb
 lin3e60_c0 lin3e17_any lin3e98_train.
Local Open Scope Z_scope.
Definition c0cost (p q : nat) (x Fb : N) : Z :=
  let PF := (2 * p + 4 + q + 2)%nat in
  16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 + 2 * Z.of_nat PF
  + Z.of_N (gB PF 0) + Z.of_N (cOvN PF).
Definition c0n0 (p q : nat) (x G Fb : N) : Z :=
  16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 + 2 * Z.of_nat (q + 2) + (aOf p x G - EvEOf p x)
  + Z.of_N (Fb - 4) + Z.of_N (sumN (dtsN q)).
Theorem c0_law p k0 jw x G Fb q (g : N) :
  win0 p k0 jw x = true -> (x < 2 * p4 (S p))%N -> (6 <= G)%N -> (4100 <= Fb)%N ->
  Ev (wFresh (S p)) - Z.of_N (G - 2) = Z.of_N (x + 2 * p4 (S p)) ->
  ((Fb - 4) mod 4 <= 2)%N ->
  4 ^ Z.of_nat q + 12 * Z.of_nat (2 * p + 4 + q + 2) <= EvEOf p x - Z.of_N (Fb - 4) ->
  c0cost p q x Fb <= Z.of_N g ->
  forall l K rr,
  4 <= c0n0 p q x G Fb /\
  cfgR (ls l K) 2 (enc (phiO (S p) (lin3d44_partial.fresh (S p))))
       (tc t1 *> [S0]^^(N.to_nat G) *> trainR (lin3d32_climb.hc (p - 1))
          (Dd *> [S0]^^(N.to_nat Fb) *> trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr))) -[tm]->+
  lin3w_wipe.CHr l K (repeat Tp (Z.to_nat (c0n0 p q x G Fb)))
    (fzB (2 * p + 5 + q) ([S1] *> [S0]^^(Z.to_nat (Z.of_N g - c0cost p q x Fb)) *> rr)).
Proof.
  intros HW Hx HG HFb ET Hmod HI Hcost l K rr.
  set (rr1 := trainR (map N.to_nat (dtsN q)) (Db *> [S0]^^(N.to_nat g) *> rr)).
  destruct (aend0_out p k0 jw x G Fb HW Hx HG HFb ET) as [Hp Out].
  destruct (ordinary_register p x G Fb Hp Out ET (ls l K) rr1) as (w & nE & HE & LE & EE & V2 & R).
  assert (Hne : w <> []) by (intro E0; rewrite E0 in LE; cbn in LE; lia).
  assert (EwE : Ew w = EvEOf p x) by (rewrite <- Ew_Ev; exact EE).
  destruct (dead_lawC [] w (Fb - 4) q eq_refl Hne Hmod ltac:(rewrite LE, EwE; exact HI))
    as (Z & k & ck & A1 & A2 & A3 & A4 & A5 & A6 & RD).
  rewrite LE in A3, A5. rewrite EwE in A4.
  set (PF := (2 * p + 4 + q + 2)%nat) in *.
  set (A := absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q)) in *.
  destruct (okG_blk Z A1) as (HfZ & HltZ & _). rewrite A3 in HltZ.
  pose proof (lin3e98_case.life_val PF Z A1 A3) as UP.
  pose proof (idx3 Z HfZ) as I3Z. rewrite A3, Ew_Ev in I3Z.
  pose proof (idx3 w (proj1 (okG_blk w HE))) as I3w. rewrite LE, EE in I3w.
  set (used := usedFN (FE PF t1) (idx Z) (idx Z)) in *.
  assert (Ecost : Z.of_nat ck + Z.of_N used + Z.of_N (cOvN PF) = c0cost p q x Fb).
  { unfold c0cost. cbv zeta. fold PF A. (clear - A A4 HFb HG Hp PF UP used; lia). }
  set (g' := Z.to_N (Z.of_N g - c0cost p q x Fb)).
  assert (Eg : (N.to_nat g - ck)%nat = N.to_nat (used + cOvN PF + g')) by (unfold g'; (clear - Ecost HFb HG Hcost Hp PF used; lia)).
  assert (En0 : c0n0 p q x G Fb = Z.of_N (3 * idx Z + N.of_nat (3 * k + nE) + 4)).
  { unfold c0n0,aOf. fold A. (clear - A A4 A6 EE HFb HG Hp I3Z I3w PF V2 w; lia). }
  split; [rewrite En0;clear;lia|].
  eapply progress_trans; [exact R|].
  rewrite (regET_phi (2 * p + 4) w HE LE).
  pose proof (RD (N.to_nat g) ltac:((clear - Ecost Eg HFb HG Hcost Hp PF g' used; lia)) (ls l K) (nE) rr) as R2.
  unfold rr1. rewrite <- dts_dtsN in R2.
  eapply evstep_progress_trans; [exact R2|].
  pose proof (ovf1 (2 * p + 5 + q) (idx Z) l K (N.of_nat (3 * k + nE)) g' rr ltac:((clear - HFb HG Hp; lia))
                ltac:(replace (S (2 * p + 5 + q)) with PF by (unfold PF; (clear; lia)); exact HltZ)) as R3.
  replace (S (2 * p + 5 + q)) with PF in R3 by (unfold PF; (clear; lia)).
  destruct (regE_phi PF Z A1 A3) as [E1 _]. rewrite E1 in R3.
  rewrite Eg. fold used in R3. rewrite Nat2N.id in R3.
  rewrite En0. replace (Z.to_nat (Z.of_N (3 * idx Z + N.of_nat (3 * k + nE) + 4)))
    with (N.to_nat (3 * idx Z + N.of_nat (3 * k + nE) + 4)) by (clear; lia).
  replace (Z.to_nat (Z.of_N g - c0cost p q x Fb)) with (N.to_nat g') by (unfold g'; (clear; lia)).
  exact R3.
Qed.
Lemma c0cost_bnd p q x Fb : let PF := (2 * p + 4 + q + 2)%nat in
  let A := absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) in
  16 * A + 16 + 2 * Z.of_nat PF <= c0cost p q x Fb <= 16 * A + 16 + 5 * Z.of_nat PF + 4.
Proof.
  intros PF A. unfold c0cost. cbv zeta. fold PF A. pose proof (lin3e98_case.window PF). lia.
Qed.
Lemma c0cost_pos p q x Fb :
  4 ^ Z.of_nat q + 12 * Z.of_nat (2 * p + 4 + q + 2) <= EvEOf p x - Z.of_N (Fb - 4) -> 0 < c0cost p q x Fb.
Proof.
  intro HI. pose proof (absI_dts_lower q (EvEOf p x - Z.of_N (Fb - 4)) ltac:(lia)) as B.
  pose proof (c0cost_bnd p q x Fb) as H. cbv zeta in H. lia.
Qed.
End lin3e121_c0.

Module lin3e131_frzv3.
Import lin3s7_blk lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e82_word lin3c1_entry lin3c2_coll lin3e51_blife
 lin3e51_wake lin3e51_wakef lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz.
Lemma c_f11_2 : forall l r, l {{B}}> [1;1;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_f11_3 : forall l r, l {{B}}> [1;1;0;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_f011_2 : forall l r, l {{B}}> [0;1;1;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_f011_3 : forall l r, l {{B}}> [0;1;1;0;0;0;1;1;1;1;1;1;1;0] *> r -[tm]->* l <* <[1;1;1;1;1;1;1;1;0;1;1;0;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Local Open Scope nat_scope.
Lemma fcontact l gg L K Y r : l <= 1 -> 2 <= gg <= 3 ->
  CBr L K [] (tc (tailOf l) *> [S0]^^gg *> [S1]^^7 *> rs (T1 :: Y) r) -[tm]->* CBr (base (ls L ((l + gg + 4) :: K)) 2) [3] Y r.
Proof.
  intros Hl Hg. eapply evstep_trans; [|apply st_T1r].
  assert (C : (l = 0 \/ l = 1) /\ (gg = 2 \/ gg = 3)) by lia. destruct C as [[-> | ->] [-> | ->]];
    unfold CBr, base; cbn [tailOf tc rs rc ls lpow Str_app app Nat.add].
  - exact (c_f11_2 (ls L K) ([S1;S1;S1] *> rs Y r)).
  - exact (c_f11_3 (ls L K) ([S1;S1;S1] *> rs Y r)).
  - exact (c_f011_2 (ls L K) ([S1;S1;S1] *> rs Y r)).
  - exact (c_f011_3 (ls L K) ([S1;S1;S1] *> rs Y r)).
Qed.
Lemma vend_s lo l Ks Kc L R : Vend lo l Ks Kc -> CBr L Ks [] (tc (tailOf lo) *> R) -[tm]->* CBr L (stkL Kc) [] (tc (tailOf l) *> R).
Proof.
  intros [[-> ->]|(-> & -> & pp & K & -> & ->)]; [apply evstep_refl|]. change (tc (tailOf 2) *> R) with ([S0;S0] *> (tc (tailOf 0) *> R)).
  change (stkL (0 :: pp :: K)) with (2 :: (2 + pp) :: stkL K). apply st_merge_end.
Qed.
Definition mv3 (n P : nat) : nat := 2 * (n + 1) * (P + 6).
Lemma dn_v3 l gg K1c P : l <= 1 -> 2 <= gg <= 3 -> AK (0 :: l :: K1c) -> (12 <= fst (st (0%nat :: l :: K1c)))%Z ->
  potD 1 (rev (0 :: l :: K1c)) <= P ->
  Inv (rev K1c ++ [l + gg + 2]) /\ (2 * fs (rev K1c ++ [(l + gg + 2)%nat]) = snd (st (0%nat :: l :: K1c)) + 2 * Z.of_nat gg + 3)%Z /\
  potD 1 (rev K1c ++ [l + gg + 2]) <= mv3 (length K1c) P.
Proof. intros Hl Hg HA H1 HP. pose proof (hf_spec (l + gg + 2)). unfold mv3. dig K1c [l + gg + 2] P HP. Qed.
(* Any object that a V register wakes behind 2 or 3 blanks (stack); the three words are instances *)
Section ObjV.
Variables (obj beh : side -> side) (N : nat).
Hypothesis STACK : forall l gg D L m r, l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> obj r) -[tm]->* cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^N *> beh r).
Lemma objV_core B0 lo P0 gg : lo <= 2 -> 2 <= gg <= 3 -> Inv (B0 ++ [lo; 0]) -> potD 1 (B0 ++ [lo; 0]) <= P0 ->
  (12 <= fst (fin (B0 ++ [lo; 0%nat])))%Z ->
  exists j Dn, Inv Dn /\ (2 * fs Dn = snd (fin (B0 ++ [lo; 0%nat])) + 2 * Z.of_nat gg + 3)%Z /\ length Dn = length B0 + 1 /\
    potD 1 Dn <= mv3 (length B0) P0 /\
    forall l n r, cfgR l n (enc (2 :: B0)) (tc (tailOf lo) *> [S0]^^gg *> obj r) -[tm]->*
                  cfgR l (3 * j + n) (enc (2 :: Dn)) ([S0]^^(N) *> beh r).
Proof.
  intros Hlo Hg HS1 HS2 HS3.
  destruct (preV_end [] B0 lo P0 ltac:(constructor) Hlo HS1 HS2) as (j & l & K1c & B' & lo' & Ks & [Hl _] & B1 & B2 & B3 & B4 & B5 & B6 & R1).
  cbn [app rev] in B5, B6, R1. rewrite app_nil_r in B6. rewrite <- B2 in HS3.
  destruct (dn_v3 l gg K1c P0 Hl Hg B1 HS3 B4) as (I1 & I2 & I3).
  exists (1 + j), (rev K1c ++ [l + gg + 2]). split; [exact I1|]. split; [rewrite I2, B2; reflexivity|].
  split; [rewrite length_app, length_rev; cbn [length]; lia|]. split; [rewrite <- B3; exact I3|].
  intros l0 n r. eapply evstep_trans; [apply R1|].
  change (enc (2 :: B')) with (Tp :: T1 :: enc B').
  eapply evstep_trans; [apply progress_evstep, st_gadgetr|].
  eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ B5)|].
  eapply evstep_trans; [apply (vend_s _ _ _ _ _ _ B6)|].
  rewrite stkL_stk.
  eapply evstep_trans; [apply (STACK l gg (1 :: rev K1c) l0 (3 + (3 * j + n)) r Hl Hg); discriminate|].
  cbn [inc_head app]. replace (3 * (1 + j) + n) with (3 + (3 * j + n)) by lia. apply evstep_refl.
Qed.
Theorem objV_g23_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= N ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> obj r) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hg Hh HX HE HS HR. destruct (regV_form X HX) as (B & lo & ED & Hlo & LB0 & EV & ET).
  assert (LX : 1 <= length X) by (destruct X; [congruence|cbn; lia]).
  destruct (hd1_string h X Hh ltac:(lia)) as (S1 & S2 & S3 & S4).
  rewrite ED, app_assoc in S1, S2, S3, S4.
  assert (LB : length ([h] ++ B) = 2 * length X).
  { cbn [app length]. lia. }
  destruct (objV_core ([h] ++ B) lo (length X) gg Hlo Hg S1 S2
              ltac:(h01 h; lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct (finish tE [] Dn (mv3 (2 * length X) (length X)) (length X) (or_introl eq_refl) eq_refl F1 F4
              ltac:(lia) LX ltac:(h01 h; lia)) as (Z & k & c & A1 & A2 & A3 & A4 & A5 & R).
  exists Z, (k + j), c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
  split; [unfold Eh, hv; rewrite A3, !p4S; h01 h; (clear - A4 F2 S3 S4;lia)|]. split; [lia|].
  intros l0 n r. rewrite EV, ET.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N) with (c + (N - c)) at 1 by lia. rewrite zeros_add.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
Theorem objV_g23_nil gg X : 2 <= gg <= 3 -> 2 <= length X -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X <= N ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^gg *> obj r) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(N - c) *> beh r).
Proof.
  intros Hg LX HE HS HR. assert (HX : X <> []) by (intro E; subst X; cbn in LX; lia). destruct (regV_form X HX) as (B & lo & ED & Hlo & LB0 & EV & ET).
  pose proof (Inv_dg0 X ltac:(lia)) as S1. pose proof (potD_dg0 X) as S2. destruct (fin_dg0 X) as [S3 S4].
  rewrite ED in S1, S2, S3, S4.
  assert (LB : length B = 2 * length X - 1).
  { cbn [app length]. lia. }
  destruct (objV_core B lo (length X) gg Hlo Hg S1 S2 ltac:(clear - HE S3;lia)) as (j & Dn & F1 & F2 & F3 & F4 & R1).
  rewrite LB in F3, F4.
  destruct X as [|x0 X']; [congruence|]. cbn [length] in *. rewrite p4S in *.
  destruct (finish2c tE Dn (mv3 (2 * S (length X') - 1) (S (length X'))) (length X') (or_introl eq_refl) F1 F4
              ltac:(clear - F2 F3 LX S3 S4;lia) ltac:(clear - LX;lia) ltac:(clear - F2 HS Hg S4;lia)) as (h & Z & k & c & Hh & A1 & A2 & A3 & A4 & A5 & R).
  exists h, Z, (k + j), c. split; [exact Hh|]. split; [exact A1|]. split; [exact A2|]. split; [lia|].
  split; [unfold Eh, hv; rewrite A3; cbn [length]; rewrite !p4S; h01 h; lia|]. split; [lia|].
  intros l0 n r. rewrite EV, ET.
  eapply evstep_trans; [exact (R1 l0 n r)|].
  replace (N) with (c + (N - c)) at 1 by lia. rewrite zeros_add.
  replace (3 * (k + j) + n) with (3 * k + (3 * j + n)) by lia. apply (R l0 (3 * j + n) _).
Qed.
End ObjV.
Section FrzV3.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Lemma v3_stack l gg D L m r : l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
  cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^(6 * Lp p) *> fbehind p g r).
Proof.
  intros Hl Hg HD. unfold fzB.
  eapply evstep_trans; [apply (fcontact l gg (base L m) (stk D) _ _ Hl Hg)|].
  eapply evstep_trans; [exact (Blife_core p (fzr p) Hp (fzr_eq p) _ N g r HN)|].
  exact (result_extra _ _ _ _ (base L m) D (l + gg) (result_B p ([S0]^^g *> r)) HD).
Qed.
End FrzV3.
End lin3e131_frzv3.

Module lin3z07_low.
Import lin3t_round lin3b1_jump lin3d14_kappa lin3d16_comp lin3e35_kap lin3e35_cst.
Local Open Scope N_scope.
End lin3z07_low.
