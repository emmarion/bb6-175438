From L3 Require Import e0_to_e0_fastphi e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From BusyCoq Require BB62 Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3s7_blk lin3e8_arith lin3e15_ucls.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3r20_round lin3r20_jumpc lin3s7_blk lin3r13_psi lin3e8_arith lin3e9_unit lin3e15_ucls.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
Local Open Scope N_scope.
Definition kap (P : nat) : N := cellsW (blkN P (LpN P - 3)).
Lemma uE_zero q : usedEndF q t1 = 0%nat.
Proof.
  rewrite usedEndF_eq. unfold usedEnd, cdiff. cbn [phiF endF fst snd phiO Nat.eqb].
  rewrite !rl_enc. cbn [dsum length]. lia.
Qed.
Lemma cellsO P s : cellsFN (FO P t1) s = (rl (enc (phiO P (N.to_nat s))) + 1)%nat.
Proof. unfold cellsFN. destruct (phiFN_O P s) as [-> ->]. reflexivity. Qed.
Lemma cQ_cells P : (1 <= P)%nat ->
  (cellsFN (FO P t1) (scN P + 1) + cQ (S P) = cellsFN (FO P t1) (scN P) + 3)%nat.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5. pose proof (LpN_eq P) as EL.
  unfold cQ. replace (S P - 1)%nat with P by lia.
  assert (EX : phiOF P (2 * lin3e0_fastphi.LpF P - 1) = phiO P (2 * Lp P - 1)).
  { rewrite lin3e0_fastphi.LpF_eq, LpN_eq.
    replace (2 * N.of_nat (Lp P) - 1)%N with (N.of_nat (2 * Lp P - 1)) by lia. apply phiOF_eq. }
  rewrite EX.
  destruct (conjO P (2 * Lp P - 1) t1 (or_intror eq_refl) ltac:(lia)) as [c Hc]. rewrite Hc.
  apply roundT_cells in Hc. rewrite !cellsO.
  replace (N.to_nat (scN P + 1)) with (2 * Lp P - 1)%nat by (unfold scN; lia).
  replace (N.to_nat (scN P)) with (2 * Lp P - 1 - 1)%nat by (unfold scN; lia).
  cbn [tlen tc length] in Hc. lia.
Qed.
Lemma cells_sc P : (1 <= P)%nat -> N.of_nat (cellsFN (FO P t1) (scN P)) = 12 + 6 * N.of_nat P + kap P.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  rewrite (cells_fam (FO P t1) (scN P) (or_intror eq_refl)) by (unfold scN; cbn [maxSN]; lia).
  unfold hdF, rrF, gB, kap, scN. cbn [isOdd levF baseF tlen tc length].
  destruct (N.eqb_spec (2 * LpN P - 2) 0); [lia|]. destruct (N.leb_spec (2 * LpN P - 2) (LpN P)); [lia|].
  replace (2 * LpN P - 2 - LpN P - 1) with (LpN P - 3) by lia. lia.
Qed.
Lemma cells_sc1 P : (1 <= P)%nat ->
  N.of_nat (cellsFN (FO P t1) (scN P + 1)) = 12 + 6 * N.of_nat P + cellsW (blkN P (LpN P - 2)).
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  rewrite (cells_fam (FO P t1) (scN P + 1) (or_intror eq_refl)) by (unfold scN; cbn [maxSN]; lia).
  unfold hdF, rrF, gB, scN. cbn [isOdd levF baseF tlen tc length].
  destruct (N.eqb_spec (2 * LpN P - 2 + 1) 0); [lia|]. destruct (N.leb_spec (2 * LpN P - 2 + 1) (LpN P)); [lia|].
  replace (2 * LpN P - 2 + 1 - LpN P - 1) with (LpN P - 2) by lia. lia.
Qed.
Lemma cells_0 P : (1 <= P)%nat ->
  N.of_nat (cellsFN (FO (S P) t1) 0) = 21 + 6 * N.of_nat P + cellsW (blkN P (LpN P - 2)).
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  rewrite (cells_fam (FO (S P) t1) 0 (or_intror eq_refl)) by (cbn [maxSN]; lia).
  unfold hdF, rrF, gB. cbn [isOdd levF baseF tlen tc length N.eqb].
  rewrite LpN_S. cbn [blkN].
  destruct (N.eqb_spec (4 * LpN P + 1 - 1) 0); [lia|]. destruct (N.leb_spec (4 * LpN P + 1 - 1) (LpN P)); [lia|].
  destruct (N.leb_spec (4 * LpN P + 1 - 1) (2 * LpN P)); [lia|].
  destruct (N.eqb_spec (4 * LpN P + 1 - 1) (2 * LpN P + 1)); [lia|].
  destruct (N.leb_spec (4 * LpN P + 1 - 1) (3 * LpN P + 1)); [lia|].
  replace (4 * LpN P + 1 - 1 - 3 * LpN P - 2) with (LpN P - 2) by lia. cbn [cellsW ccl]. lia.
Qed.
Lemma Kc1 P : Kc (FO P t1) 1 = (- 10 - 4 * Z.of_nat P)%Z.
Proof. unfold Kc, offR. cbn [isOdd levF baseF tlen tc length N.eqb Pos.eqb]. lia. Qed.
Lemma AP_closed P : (1 <= P)%nat ->
  AP P = (6 * Z.of_N (LpN P) - 8 - 2 * Z.of_nat P - Z.of_N (kap P))%Z.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5. pose proof (cells_sc P HP) as E.
  unfold AP, psiC, psi. rewrite Kc1. apply (f_equal Z.of_N) in E. rewrite nat_N_Z in E.
  rewrite E. unfold scN. lia.
Qed.
Theorem KU_closed P : (1 <= P)%nat ->
  KU P = (24 * Z.of_N (LpN P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kap P))%Z.
Proof. intro HP. pose proof (LpN_ge5 P HP) as H5. unfold KU. rewrite (AP_closed P HP). unfold scN. lia. Qed.
Theorem KR_KU P : (1 <= P)%nat -> KR P = KU P.
Proof.
  intro HP. pose proof (LpN_ge5 P HP) as H5.
  pose proof (cQ_cells P HP) as E1. pose proof (cells_sc1 P HP) as E2. pose proof (cells_0 P HP) as E3.
  pose proof (cells_sc P HP) as E4.
  unfold KR, KU. rewrite uE_zero, (Kc1 (S P)), (AP_closed P HP). unfold psi, scN. lia.
Qed.
Lemma lowW_app T a : forall h, lowW T (a + h) = lowW (T / 4 ^ N.of_nat h) a ++ lowW T h.
Proof.
  induction a as [|a IH]; intro h; [reflexivity|].
  cbn [Nat.add lowW app]. rewrite IH. f_equal. f_equal.
  rewrite N.Div0.div_div. f_equal. f_equal.
  rewrite <- N.pow_add_r. f_equal. lia.
Qed.
Definition mZ (h : nat) : Z := (4 ^ Z.of_nat (S h))%Z.
(* At the first level the last digit is D. Keep the prefix and
   leading bit read by the general crossing, also for the exit. *)
Definition first_prefix P r :=
  firstn (P-1) (lowW (Z.to_N (Y1 P r)) P).
Definition first_bit P r := 4 ^ N.of_nat (S P) <=? Z.to_N (Y1 P r).
Definition LandP P r := LandW (uc110 pD) P r (first_prefix P r) (first_bit P r).
Definition exS P r := exSG (uc110 pD) P (first_prefix P r) (first_bit P r).
Definition exN P r := exNG (uc110 pD) P (first_prefix P r) (first_bit P r).
Definition RangeZ (P : nat) (rz : Z) : Prop :=
  (Z.of_N (RloN P) <= rz /\ 0 <= AP P - (rz - 1) < 2 * 4 ^ Z.of_nat (S P))%Z.
Lemma mZ_pos h : (0 < mZ h)%Z.
Proof. unfold mZ. apply Z.pow_pos_nonneg; lia. Qed.
Lemma mZ_4 h : (mZ h = 4 * 4 ^ Z.of_nat h)%Z.
Proof. unfold mZ. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity. Qed.
Lemma mod_mZ_4 h a : ((a mod mZ h) mod 4 = a mod 4)%Z.
Proof.
  symmetry. apply Zmod_div_mod; [lia|apply mZ_pos|]. exists (4 ^ Z.of_nat h)%Z. rewrite mZ_4. lia.
Qed.
Fixpoint trailR (Gs : list N) (rr : side) : side :=
  match Gs with
  | [] => rr
  | G2 :: Gs' => [S1]^^6 *> [S0]^^(N.to_nat G2) *> trailR Gs' rr
  end.
Fixpoint crossSt (P : nat) (s n G : N) (Gs : list N) : list N * N * N * N :=
  match Gs with
  | [] => ([], s, n, G)
  | G2 :: Gs' =>
    let r := G - bOf (S P) s in
    let '(Bs, s', n', Ge) := crossSt P (exS P r) (exN P r) (G2 - 4) Gs' in
    (Bs ++ [6 + 3 * s + n], s', n', Ge)
  end.
Definition btoks (Bs : list N) : list nat := flat_map (fun X => [2%nat; N.to_nat X]) Bs.
Definition gz (G2 : N) : Z := (Z.of_N G2 - 4)%Z.
Fixpoint CrossZ (P : nat) (rz : Z) (Gs : list N) : Prop :=
  match Gs with
  | [] => True
  | G2 :: Gs' => (0 <= rz)%Z /\ LandP P (Z.to_N rz) /\ 4096 <= G2 /\ CrossZ P (gz G2 + 4 * rz - KR P) Gs'
  end.
Lemma btoks_app A B : btoks (A ++ B) = btoks A ++ btoks B.
Proof. unfold btoks. apply flat_map_app. Qed.
Lemma trR_ne K r Gs : trR K r Gs <> [].
Proof. destruct Gs; discriminate. Qed.
Fixpoint RangeAll (P : nat) (rz : Z) (Gs : list N) : Prop :=
  match Gs with
  | [] => True
  | G2 :: Gs' => RangeZ P rz /\ RangeAll P (gz G2 + 4 * rz - KR P) Gs'
  end.
Definition gapRes (P h : nat) (c : Z) : Z := ((KR P + 4 - 3 * c) mod mZ h)%Z.
Definition GapOK (P h : nat) (c : Z) (G2 : N) : Prop := 4096 <= G2 /\ (Z.of_N G2 mod mZ h = gapRes P h c)%Z.
Lemma res_step P h c rz G2 : (rz mod mZ h = c)%Z -> (Z.of_N G2 mod mZ h = gapRes P h c)%Z ->
  ((gz G2 + 4 * rz - KR P) mod mZ h = c)%Z.
Proof.
  intros Hr Hg. pose proof (mZ_pos h) as Hm. unfold gapRes, gz in *.
  pose proof (Z.div_mod (Z.of_N G2) (mZ h) ltac:(lia)) as D1.
  pose proof (Z.div_mod rz (mZ h) ltac:(lia)) as D3. rewrite Hg in D1. rewrite Hr in D3.
  set (q1 := (Z.of_N G2 / mZ h)%Z) in *. set (q2 := ((KR P + 4 - 3 * c) / mZ h)%Z) in *. set (q3 := (rz / mZ h)%Z) in *.
  assert (E : (Z.of_N G2 - 4 + 4 * rz - KR P = c + (q1 - q2 + 4 * q3) * mZ h)%Z) by lia.
  rewrite E, Z.mod_add by lia. rewrite <- Hr. apply Z.mod_mod. lia.
Qed.
Theorem res_keep P h c : forall Gs rz, (rz mod mZ h = c)%Z -> Forall (GapOK P h c) Gs ->
  Forall (fun r => r mod mZ h = c)%Z (trR (KR P) rz (map gz Gs)).
Proof.
  induction Gs as [|G2 Gs IH]; intros rz Hr HG; cbn [map trR]; [repeat constructor; exact Hr|].
  pose proof (Forall_inv HG) as [Hg1 Hg2]. pose proof (Forall_inv_tail HG) as HG'. constructor; [exact Hr|].
  apply IH; [exact (res_step P h c rz G2 Hr Hg2)|exact HG'].
Qed.
Lemma block_res P h c r : (r mod mZ h = c)%Z -> ((KR P + 6 - 3 * r - 2) mod mZ h = gapRes P h c)%Z.
Proof.
  intro Hr. pose proof (mZ_pos h) as Hm. unfold gapRes.
  pose proof (Z.div_mod r (mZ h) ltac:(lia)) as D. rewrite Hr in D.
  replace (KR P + 6 - 3 * r - 2)%Z with (KR P + 4 - 3 * c + (- 3 * (r / mZ h)) * mZ h)%Z by lia.
  apply Z.mod_add. lia.
Qed.
Lemma RangeAll_trR P : forall Gs rz,
  RangeAll P rz Gs <-> Forall (RangeZ P) (removelast (trR (KR P) rz (map gz Gs))).
Proof.
  induction Gs as [|G2 Gs IH]; intro rz; cbn [RangeAll map trR].
  - cbn. split; [constructor|exact (fun _ => I)].
  - assert (ERL : forall (x : Z) l, l <> [] -> removelast (x :: l) = x :: removelast l)
      by (intros x l Hl; destruct l; [contradiction|reflexivity]).
    rewrite ERL by apply trR_ne. rewrite IH. split.
    + intros [A B]. constructor; assumption.
    + intro H. inversion H; subst. split; assumption.
Qed.
Definition KUc (P : nat) : Z := (24 * Z.of_N (LpN P) - 6 * Z.of_nat P + 2 - 3 * Z.of_N (kap P))%Z.
Lemma KUc_ok P : (1 <= P)%nat -> KUc P = KU P /\ KUc P = KR P.
Proof. intro HP. rewrite (KR_KU P HP), (KU_closed P HP). split; reflexivity. Qed.
