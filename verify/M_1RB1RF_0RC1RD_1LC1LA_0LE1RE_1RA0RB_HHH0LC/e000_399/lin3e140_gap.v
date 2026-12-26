From L3 Require Import lin3e16_turn.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e16_child lin3e35_kap lin3e35_cst.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_ind lin3e76_gap lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e95_end lin3e72_join lin3e96_ind lin3e93_sweep lin3b1_jump lin3e137_end lin3e140_dth lin3e140_val.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma pow2_lin n : (40 <= n)%nat -> 1000000000 * Z.of_nat n <= 2 ^ Z.of_nat n.
Proof.
  induction 1 as [|n Hn IH]; [vm_compute; discriminate|].
  replace (Z.of_nat (S n)) with (Z.succ (Z.of_nat n)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma Ai_le i : (Z.of_N (lin3e36_res.Ai i) + 1 <= 16 ^ Z.of_nat i).
Proof.
  induction i as [|i IH]; [cbn; lia|]. cbn [lin3e36_res.Ai].
  replace (Z.of_nat (S i)) with (Z.succ (Z.of_nat i)) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma gap_num (W WW F x g kc kp c1 l P0 Lq A B : Z) :
  F = 4 * WW -> 1000000000 * W <= WW -> 1000000000 * (P0 + 1) <= W -> 487 <= P0 -> P0 = 23 * l + 4 ->
  6 * P0 <= kc -> kc <= 7 * P0 + 15 -> kp = 3 * kc - 12 * (P0 + 1) - 28 ->
  c1 = 20 * W + 1010 * l + 326 - 5 * (2 * P0 + 2 + kc) ->
  3 * x = 2 * g + kc + 2 * P0 + 2 -> 0 <= g -> 16 * g <= WW + W + 976 -> 3 * Lq + 1 = F ->
  A = 44 * F - 2610 * x - 180 * c1 + 60 * kc - 30 * kp - 240 * (P0 + 3) + 140 ->
  B = - 240 * (P0 + 3) - 254 + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 120 * P0 + 700 ->
  1000 <= A /\ 0 <= B /\ 30 * (2 * (4 * F) + 8 * Lq + 4 + 12 * (P0 + 2)) <= 1000 * F.
Proof. intros. lia. Qed.
Theorem gapL m Fb1 (X0 : N) :
  let ka := (S m + 2)%nat in
  30 * (Z.of_N X0 - 6) = L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
                           (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) ->
  needL m Fb1 + 12 * Z.of_nat (qS m) <= Z.of_N X0 - 6.
Proof.
  intros ka EL. pose proof (needL_ub m Fb1) as HU.
  assert (Hk : (3 <= ka)%nat) by (unfold ka; lia).
  destruct (fitsL m) as [[_ HF] H4]. fold ka in HF.
  assert (HF1 : fitsK ka (nnL m - 1)) by (split; lia).
  destruct (last_chunk_nums ka (nnL m - 1) Hk HF1) as [E3 _]. cbv zeta in E3.
  set (x := Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) in *.
  set (i := (i0K ka + (nnL m - 1))%nat) in *.
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (lin3e76_gap.P0K_real (S m) (seqL m) ltac:(lia) HN HL) as EP. fold ka in EP.
  assert (Eq : qS m = (P0K ka + 2)%nat) by (unfold qS; lia).
  rewrite Eq in *. replace (P0K ka + 2 - 1)%nat with (S (P0K ka)) in HU by lia.
  pose proof (lin3e35_cst.P0_ge ka Hk) as HP0.
  pose proof (lin3e35_hcr.c1Z_K ka Hk (kcK ka)) as Ec1.
  pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)) as ElK.
  pose proof (lin3e35_hcr.pow4_L (S (P0K ka))) as EL4. rewrite LpN_eq, nat_N_Z in EL4.
  set (W := 2 ^ Z.of_nat (PbK ka)) in *.
  assert (EF : FF (P0K ka) = 4 * (W * W)).
  { unfold FF, W, PbK. replace (Z.of_nat (P0K ka + 2)) with (1 + Z.of_nat (S (P0K ka))) by lia.
    rewrite Z.pow_add_r by lia. change (4 ^ 1) with 4. f_equal.
    change 4 with (2 ^ 2). rewrite <- Z.pow_mul_r by lia. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  assert (EF4 : 4 ^ Z.of_nat (S (S (P0K ka))) = FF (P0K ka)) by (unfold FF; f_equal; lia).
  assert (E4q : 4 ^ Z.of_nat (S (P0K ka + 2)) = 4 * FF (P0K ka)).
  { unfold FF. replace (Z.of_nat (S (P0K ka + 2))) with (Z.succ (Z.of_nat (P0K ka + 2))) by lia. rewrite Z.pow_succ_r by lia. reflexivity. }
  assert (HW9 : 1000000000 * (Z.of_nat (P0K ka) + 1) <= W).
  { pose proof (pow2_lin (PbK ka) ltac:(unfold PbK; lia)) as H. unfold PbK in *. fold W in H. lia. }
  assert (HWW : 1000000000 * W <= W * W) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (Hka : Z.of_nat ka < 4 ^ Z.of_nat ka) by (apply Z.pow_gt_lin_r; lia).
  assert (EP0 : Z.of_nat (P0K ka) = 23 * Z.of_N (lK ka) + 4) by (unfold P0K; lia).
  assert (Hkc : 6 * Z.of_nat (P0K ka) <= kcK ka /\ kcK ka <= 7 * Z.of_nat (P0K ka) + 15).
  { unfold kcK. pose proof (Nat.Div0.div_le_upper_bound (ka - 3) 2 ka ltac:(lia)).
    pose proof (Nat.Div0.div_le_upper_bound ka 2 ka ltac:(lia)). destruct (Nat.odd ka); lia. }
  set (g := Z.of_N (GK ka i)) in *.
  set (cz := Z.of_N (cK ka)). set (S16 := 16 ^ Z.of_nat i).
  assert (HS16 : 0 < S16) by (unfold S16; apply Z.pow_pos_nonneg; lia).
  assert (Hcz : 0 <= cz /\ cz <= 126 * 4 ^ Z.of_nat ka).
  { unfold cz, cK, uK. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow, nat_N_Z. change (Z.of_N 348) with 348. change (Z.of_N 120) with 120. change (Z.of_N 4) with 4.
    assert (64 <= 4 ^ Z.of_nat ka) by (change 64 with (4 ^ 3); apply Z.pow_le_mono_r; lia). lia. }
  assert (HWp : 4096 * (4 ^ Z.of_nat ka * S16) <= W).
  { unfold W, S16. apply Z.le_trans with (2 ^ Z.of_nat (4 * (i0K ka + nnL m) + 2 * ka + 8)); [|apply Z.pow_le_mono_r; lia].
    replace (Z.of_nat (4 * (i0K ka + nnL m) + 2 * ka + 8)) with (12 + (2 * Z.of_nat ka + 4 * Z.of_nat i)) by (unfold i; lia).
    rewrite !Z.pow_add_r, !Z.pow_mul_r by lia. change (2 ^ 12) with 4096. change (2 ^ 2) with 4. change (2 ^ 4) with 16. lia. }
  assert (HcS : 32 * (cz * S16) <= W).
  { apply Z.le_trans with (32 * (126 * 4 ^ Z.of_nat ka * S16)); [apply Z.mul_le_mono_nonneg_l; [lia|apply Z.mul_le_mono_nonneg_r; lia]|].
    assert (0 <= 4 ^ Z.of_nat ka * S16) by (apply Z.mul_nonneg_nonneg; lia). lia. }
  assert (HcS0 : 0 <= cz * S16) by (apply Z.mul_nonneg_nonneg; lia).
  assert (HcA : Z.of_N (cK ka * lin3e36_res.Ai i) <= cz * S16).
  { rewrite N2Z.inj_mul. fold cz. apply Z.mul_le_mono_nonneg_l; [lia|]. pose proof (Ai_le i). fold S16 in H. lia. }
  assert (Hg : 0 <= g /\ g <= 2 * (cz * S16 * W) + cz * S16 + 61).
  { split; [unfold g; lia|]. unfold g, GK.
    assert (E1 : Z.of_N (2 * cK ka * 2 ^ N.of_nat (PbK ka) * 16 ^ N.of_nat i) = 2 * (cz * S16 * W)).
    { rewrite !N2Z.inj_mul, !N2Z.inj_pow, !nat_N_Z. change (Z.of_N 2) with 2. change (Z.of_N 16) with 16. unfold cz, W, S16. ring. }
    set (t1 := (2 * cK ka * 2 ^ N.of_nat (PbK ka) * 16 ^ N.of_nat i)%N) in *.
    set (t2 := (cK ka * lin3e36_res.Ai i)%N) in *. lia. }
  assert (HcSW : 32 * (cz * S16 * W) <= W * W).
  { replace (32 * (cz * S16 * W)) with (32 * (cz * S16) * W) by ring. apply Z.mul_le_mono_nonneg_r; lia. }
  assert (Hg16 : 16 * g <= W * W + W + 976) by lia.
  rewrite Ec1 in EL. fold W in EL.
  set (F := FF (P0K ka)) in *. set (P0 := Z.of_nat (P0K ka)) in *. set (l := Z.of_N (lK ka)) in *. set (kc := kcK ka) in *.
  set (c1 := 20 * W + 1010 * l + 326 - 5 * (2 * P0 + 2 + kc)) in *.
  set (kp := kpZ (P0K ka) kc) in *.
  set (A := 44 * F - 2610 * x - 180 * c1 + 60 * kc - 30 * kp - 240 * (P0 + 3) + 140).
  set (B := - 240 * (P0 + 3) - 254 + 30 * kc + 855 * x + 45 * c1 - 30 * kp + 120 * P0 + 700).
  assert (ELAB : L30 (P0K ka) c1 kp kc x = F * A + B).
  { unfold L30, PO30, CD15. fold F P0. unfold A, B. ring. }
  assert (Ekp : kp = 3 * kc - 12 * (P0 + 1) - 28) by (unfold kp, kpZ, P0; lia).
  destruct (gap_num W (W * W) F x g kc kp c1 l P0 (Z.of_nat (Lp (S (P0K ka)))) A B EF HWW HW9 ltac:(unfold P0; lia) EP0
              (proj1 Hkc) (proj2 Hkc) Ekp eq_refl ltac:(unfold P0; lia) (proj1 Hg) Hg16 ltac:(lia) eq_refl eq_refl) as (HA & HB & HN3).
  assert (HF0 : 0 <= F) by (unfold F, FF; apply Z.pow_nonneg; lia).
  assert (HFA : F * 1000 <= F * A) by (apply Z.mul_le_mono_nonneg_l; lia).
  rewrite ELAB in EL. rewrite E4q in HU. fold F in HU. unfold P0 in *. lia.
Qed.
Definition gd2L (m : nat) (Fb1 : N) : Z :=
  let ka := (S m + 2)%nat in
  L30 (P0K ka) (c1Z (P0K ka) (dK ka) (kcK ka)) (kpZ (P0K ka) (kcK ka)) (kcK ka)
      (Z.of_nat (rk (P0K ka) (dK ka) (G0K ka) (nnL m - 1))) / 30 - needL m Fb1.
Theorem a2L_lb m Fb1 : 8 * Z.of_nat (qS m) - 5 <= a2L m Fb1.
Proof.
  unfold a2L. pose proof (valL m Fb1) as HV.
  pose proof (lin3e93_sweep.p4_eq (S (qS m))) as EP.
  assert (HP4 : 0 < 4 ^ Z.of_nat (S (qS m))) by (apply Z.pow_pos_nonneg; lia).
  assert (Hh : (hL m <= 1)%nat) by (unfold hL; destruct (Nat.even m); lia).
  assert (0 <= (1 - Z.of_nat (hL m)) * lin3e93_sweep.p4 (S (qS m))) by (rewrite EP; nia).
  lia.
Qed.
