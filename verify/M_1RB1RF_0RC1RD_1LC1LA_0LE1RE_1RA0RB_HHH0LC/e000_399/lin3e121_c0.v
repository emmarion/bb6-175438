From BusyCoq Require BB62 Helper TM.
From L3 Require lin3d32_climb lin3d44_partial lin3e98_case lin3w_wipe.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3r19_jump lin3r20_round lin3s7_blk lin3r13_psi lin3e9_unit lin3e15_psi lin3e17_val lin3e17_ddj lin3e22_aend lin3e22_fam lin3e23_seq lin3e48_abse lin3e49_te lin3e50_btrain lin3e51_wakef lin3e58_eb.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e60_c0 lin3e17_any lin3e121_law.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition c0cost (p q : nat) (x Fb : N) : Z :=
  let PF := (2 * p + 4 + q + 2)%nat in
  16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 - Z.of_N (baseF (FE PF t1)) + 2 * Z.of_nat PF
  + Z.of_nat (cellsFN (FE PF t1) 0) + Z.of_N (cOvN PF).
Definition c0n0 (p q : nat) (x G Fb : N) : Z :=
  16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 + 2 * Z.of_nat (q + 2) + (aOf p x G - EvEOf p x)
  + Z.of_N (Fb - 4) + Z.of_N (sumN (dtsN q)).
Lemma c0V_eq p q x G Fb g :
  c0V p x G Fb (dtsN q) g = ((2 * p + 5 + q)%nat, Z.to_N (c0n0 p q x G Fb), Z.to_N (Z.of_N g - c0cost p q x Fb)).
Proof.
  unfold c0V, c0n0, c0cost. cbv zeta. rewrite dtsN_length.
  replace (Nat.pred (2 * p + 4 + q + 2)) with (2 * p + 5 + q)%nat by lia.
  f_equal. f_equal. lia.
Qed.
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
  destruct (aend0_out p k0 jw x G Fb (ls l K) rr1 HW Hx HG HFb ET) as (Hp & u & nE & Hu & Lu & HE & EZ & EQ & R).
  destruct (fresh_reg (S p) ltac:(lia)) as (ER & Hw & Lw & H1).
  destruct (e22_value p true (wFresh (S p)) u G 2 nE Hp Hw Lw Hu Lu HE EZ EQ) as (V1 & V2 & _ & _).
  rewrite ET in V1. change (Z.of_nat (hdd true)) with 0 in V1, V2. change (Z.of_nat 2) with 2 in V2.
  assert (EE : Ev (wEof true u) = EvEOf p x).
  { unfold EvEOf. apply Z.div_unique_exact; [lia|]. rewrite V1. ring. }
  assert (LE : length (wEof true u) = (2 * p + 4)%nat) by (rewrite wE_length, Lu; lia).
  set (w := wEof true u) in *.
  assert (Hne : w <> []) by (intro E0; rewrite E0 in LE; cbn in LE; lia).
  assert (EwE : Ew w = EvEOf p x) by (rewrite <- Ew_Ev; exact EE).
  destruct (dead_lawC [] w (Fb - 4) q eq_refl Hne Hmod ltac:(rewrite LE, EwE; exact HI))
    as (Z & k & ck & A1 & A2 & A3 & A4 & A5 & A6 & RD).
  rewrite LE in A3, A5. rewrite EwE in A4.
  set (PF := (2 * p + 4 + q + 2)%nat) in *.
  set (A := absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q)) in *.
  destruct (okG_blk Z A1) as (HfZ & HltZ & _). rewrite A3 in HltZ.
  assert (HF : famOK (FE PF t1)) by (right; reflexivity).
  pose proof (used_psi (FE PF t1) (idx Z) (idx Z) HF ltac:(cbn [maxSN]; lia) (N.le_refl _)) as UP.
  rewrite N.sub_diag in UP.
  pose proof (psiE_G PF Z A1 A3) as PZ. rewrite PZ in UP.
  unfold psi in UP at 1. change (Z.of_N 0) with 0 in UP.
  rewrite Ew_Ev in UP.
  pose proof (idx3 Z HfZ) as I3Z. rewrite A3, Ew_Ev in I3Z.
  pose proof (idx3 w (proj1 (okG_blk w HE))) as I3w. rewrite LE, EE in I3w.
  set (used := usedFN (FE PF t1) (idx Z) (idx Z)) in *.
  assert (Ecost : Z.of_nat ck + Z.of_N used + Z.of_N (cOvN PF) = c0cost p q x Fb).
  { unfold c0cost. cbv zeta. fold PF A. lia. }
  set (g' := Z.to_N (Z.of_N g - c0cost p q x Fb)).
  assert (Eg : (N.to_nat g - ck)%nat = N.to_nat (used + cOvN PF + g')) by (unfold g'; lia).
  assert (En0 : c0n0 p q x G Fb = Z.of_N (3 * idx Z + N.of_nat (3 * k + N.to_nat nE) + 4)).
  { unfold c0n0. fold A. unfold aOf. lia. }
  split; [rewrite En0; lia|].
  rewrite ER. replace (lin3d32_climb.hc (p - 1)) with (map N.to_nat (dtsN p))
    by (replace p with (S (p - 1)) at 1 by lia; apply hc_dts).
  eapply progress_trans; [exact R|].
  rewrite (regET_phi (2 * p + 4) w HE LE).
  pose proof (RD (N.to_nat g) ltac:(lia) (ls l K) (N.to_nat nE) rr) as R2.
  unfold rr1. rewrite <- dts_dtsN in R2.
  eapply evstep_progress_trans; [exact R2|].
  pose proof (ovf1 (2 * p + 5 + q) (idx Z) l K (N.of_nat (3 * k + N.to_nat nE)) g' rr ltac:(lia)
                ltac:(replace (S (2 * p + 5 + q)) with PF by (unfold PF; lia); exact HltZ)) as R3.
  replace (S (2 * p + 5 + q)) with PF in R3 by (unfold PF; lia).
  destruct (regE_phi PF Z A1 A3) as [E1 _]. rewrite E1 in R3.
  rewrite Eg. fold used in R3. rewrite Nat2N.id in R3.
  rewrite En0. replace (Z.to_nat (Z.of_N (3 * idx Z + N.of_nat (3 * k + N.to_nat nE) + 4)))
    with (N.to_nat (3 * idx Z + N.of_nat (3 * k + N.to_nat nE) + 4)) by lia.
  replace (Z.to_nat (Z.of_N g - c0cost p q x Fb)) with (N.to_nat g') by (unfold g'; lia).
  exact R3.
Qed.
Lemma base_cells PF : (1 <= PF)%nat ->
  Z.of_nat (cellsFN (FE PF t1) 0) - Z.of_N (baseF (FE PF t1)) = Z.of_N (gB PF 0).
Proof.
  intro HP.
  assert (H0 : (0 < LpN PF)%N) by (destruct PF as [|P]; [lia|]; rewrite LpN_S; lia).
  set (Z := blkN PF 0).
  assert (A1 : okG Z) by (apply blk_okG; exact H0).
  assert (A3 : length Z = PF) by apply blkN_length.
  assert (I0 : idx Z = 0%N) by (apply idx_blkN; exact H0).
  assert (HF : famOK (FE PF t1)) by (right; reflexivity).
  pose proof (used_psi (FE PF t1) (idx Z) (idx Z) HF ltac:(cbn [maxSN]; lia) (N.le_refl _)) as UP.
  rewrite N.sub_diag in UP.
  pose proof (psiE_G PF Z A1 A3) as PZ. rewrite PZ in UP.
  unfold psi in UP at 1. change (Z.of_N 0) with 0 in UP.
  pose proof (lin3e98_case.life_val PF Z A1 A3) as LV. rewrite <- Ew_Ev in LV. lia.
Qed.
Lemma c0cost_gB p q x Fb : let PF := (2 * p + 4 + q + 2)%nat in
  c0cost p q x Fb = 16 * absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) + 16 + 2 * Z.of_nat PF + Z.of_N (gB PF 0) + Z.of_N (cOvN PF).
Proof. intro PF. unfold c0cost. cbv zeta. fold PF. pose proof (base_cells PF ltac:(unfold PF; lia)). lia. Qed.
Lemma c0cost_bnd p q x Fb : let PF := (2 * p + 4 + q + 2)%nat in
  let A := absI (EvEOf p x - Z.of_N (Fb - 4)) (dtsN q) in
  16 * A + 16 + 2 * Z.of_nat PF <= c0cost p q x Fb <= 16 * A + 16 + 5 * Z.of_nat PF + 4.
Proof.
  intros PF A. rewrite c0cost_gB. cbv zeta. fold PF A. pose proof (lin3e98_case.window PF). lia.
Qed.
Lemma c0cost_pos p q x Fb :
  4 ^ Z.of_nat q + 12 * Z.of_nat (2 * p + 4 + q + 2) <= EvEOf p x - Z.of_N (Fb - 4) -> 0 < c0cost p q x Fb.
Proof.
  intro HI. destruct (AnyE_dts2 q (EvEOf p x - Z.of_N (Fb - 4)) 0%N (12 * Z.of_nat (2 * p + 4 + q + 2)) ltac:(cbn; lia) ltac:(lia) HI) as (_ & B & _).
  pose proof (c0cost_bnd p q x Fb) as H. cbv zeta in H. lia.
Qed.
