(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure d40_to_r20_jumpc e12_to_e17_bval e22_aend_to_aend e48_to_e88_norm e50_to_e87_run
 e54_to_e121_law e86_to_e90_vfin.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e51_sweepb.
Import lin3s7_blk.
Local Open Scope N_scope.
Lemma cellsW_le3 w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
End lin3e51_sweepb.

Module lin3e98_case.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_any lin3e48_abse lin3e82_word lin3e50_sweep
 lin3e51_wakef lin3e90_mark lin3e98_train lin3e58_eb lin3r20_round lin3c3_marker.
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
Corollary lifeNeed_val q Z n : okG Z -> length Z = q ->
  Z.of_N (lin3e58_split.lifeNeed (FE q t1, idx Z, n)) = Ew Z + 2 * Z.of_nat q + Z.of_N (gB q 0) + Z.of_N (cOvN q).
Proof. intros Hok HL. cbn [lin3e58_split.lifeNeed]. rewrite N2Z.inj_add, (life_val q Z Hok HL). reflexivity. Qed.
Lemma window q : Z.of_N (gB q 0) + Z.of_N (cOvN q) <= 3 * Z.of_nat q + 4.
Proof.
  unfold gB, cOvN. pose proof (lin3e51_sweepb.cellsW_le3 (blkN q 0)) as H. rewrite blkN_length in H.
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
  destruct (jumpE [] (Forall_nil _) t1 (or_intror eq_refl) Z G Hne ltac:(rewrite HG; fold I; lia)) as (X & j0 & LX & EX & _ & R0).
  rewrite HG in EX, R0. fold I in EX. change (Z.of_N 1) with 1 in EX. change (N.to_nat 1) with 1%nat in R0.
  destruct (marker_t1_g1_law [] X eq_refl ltac:(rewrite LX, EX; fold q; lia) ltac:(rewrite LX, EX; fold q; lia))
    as (Z1 & k1 & c & A1 & A2 & A3 & A4 & A5 & R1).
  rewrite LX in A3, A5. fold q in A3, A5. unfold Eh in A4. cbn [hv] in A4. rewrite EX in A4.
  destruct (Ew_mod4 Z1) as [m1 E1].
  exists Z1, (k1 + j0)%nat, c. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [lia|]. split; [exact A5|].
  split; [exists (Z.to_nat (I + 7 - m1)); lia|].
  intros l n r. eapply evstep_trans; [apply R0|].
  assert (ES : [S0]^^h *> r = [S0]^^c *> [S0]^^(h - c) *> r).
  { rewrite <- Str_app_assoc, <- lpow_add. f_equal. f_equal. lia. }
  rewrite ES. replace (3 * (k1 + j0) + n)%nat with (3 * k1 + (3 * j0 + n))%nat by (clear;lia). apply R1.
Qed.
Theorem win_rden q Z n G h : okG Z -> length Z = q -> (1 <= q)%nat -> (G mod 4 = 1)%N ->
  let I := Ew Z - Z.of_N G in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * N.of_nat q + 28 <= h)%N ->
  exists Z1 n1 c, okG Z1 /\ (1 <= idx Z1)%N /\ length Z1 = S q /\ Ew Z1 + Z.of_N c = 4 * I + 28 /\ (c <= 32 * N.of_nat q + 28)%N /\
    (c mod 4 = 0)%N /\
    Z.of_N (lin3e58_split.lifeNeed (FE (S q) t1, idx Z1, n1)) = 4 * I + 28 - Z.of_N c + 2 * Z.of_nat (S q) + Z.of_N (gB (S q) 0) + Z.of_N (cOvN (S q)) /\
    forall l r, rden (FE q t1, idx Z, n) l ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->*
                rden (FE (S q) t1, idx Z1, n1) l ([S0]^^(N.to_nat (h - c)) *> r).
Proof.
  intros Hok HL Hq HG I H1 H2 Hh.
  assert (Hne : Z <> []) by (intro E0; subst Z; cbn in HL; lia).
  pose proof (win_law Z G (N.to_nat h) Hne HG) as WL. cbv zeta in WL. rewrite HL in WL. fold I in WL.
  destruct (WL H1 H2 ltac:(lia)) as (Z1 & k & c & A1 & A2 & A3 & A4 & A5 & (m & A6) & R).
  exists Z1, (N.of_nat (3 * k + N.to_nat n)), (N.of_nat c).
  split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [rewrite nat_N_Z; exact A4|]. split; [lia|].
  split; [rewrite A6; replace (N.of_nat (4 * m)) with (N.of_nat m * 4)%N by lia; apply N.Div0.mod_mul|].
  split; [rewrite (lifeNeed_val (S q) Z1 _ A1 A3), nat_N_Z; lia|].
  intros l r. unfold rden.
  destruct (regE_phi q Z Hok HL) as [E1 E2]. rewrite E1, E2.
  destruct (regE_phi (S q) Z1 A1 A3) as [E3 E4]. rewrite E3, E4.
  replace (N.to_nat (h - N.of_nat c)) with (N.to_nat h - c)%nat by lia. rewrite Nat2N.id. exact (R l (N.to_nat n) r).
Qed.
Theorem eb_rden q Z n G h : okG Z -> length Z = q -> (1 <= q)%nat -> (G mod 4 = 1)%N ->
  let I := Ew Z - Z.of_N G in
  8 * Z.of_nat q <= I -> I + 9 <= 4 * 4 ^ Z.of_nat q -> (32 * N.of_nat q + 28 <= h)%N ->
  let need := 4 * I + 28 + 2 * Z.of_nat (S q) + Z.of_N (gB (S q) 0) + Z.of_N (cOvN (S q)) in
  need <= Z.of_N h ->
  exists Zc, forall l K r,
    rden (FE q t1, idx Z, n) (ls l K) ([S0]^^(N.to_nat G) *> mk6 *> [S0]^^(N.to_nat h) *> r) -[tm]->+
    lin3w_wipe.CHr l K (repeat Tp Zc) (fzB q ([S1] *> [S0]^^(Z.to_nat (Z.of_N h - need)) *> r)).
Proof.
  intros Hok HL Hq HG I H1 H2 Hh need HB.
  destruct (win_rden q Z n G h Hok HL Hq HG H1 H2 Hh) as (Z1 & n1 & c & A1 & A2 & A3 & A4 & A5 & A6 & A7 & R). fold I in A4, A7.
  destruct (okG_blk Z1 A1) as (_ & Hlt & _). rewrite A3 in Hlt.
  exists (N.to_nat (3 * idx Z1 + n1 + 4)). intros l K r.
  eapply evstep_progress_trans; [apply R|]. unfold rden. cbn [lin3e58_split.lifeNeed] in A7.
  pose proof (ovf1 q (idx Z1) l K n1 (Z.to_N (Z.of_N h - need)) r Hq Hlt) as RO.
  replace (snd (phiFN (FE (S q) t1) (idx Z1))) with t1 by (symmetry; apply (regE_phi (S q) Z1 A1 A3)).
  replace (N.to_nat (usedFN (FE (S q) t1) (idx Z1) (idx Z1) + cOvN (S q) + Z.to_N (Z.of_N h - need))) with (N.to_nat (h - c)) in RO by (unfold need; (clear - A5 A7 H1 HB HG Hh Hq I need;lia)).
  replace (N.to_nat (Z.to_N (Z.of_N h - need))) with (Z.to_nat (Z.of_N h - need)) in RO by (clear - need;lia). exact RO.
Qed.
End lin3e98_case.
