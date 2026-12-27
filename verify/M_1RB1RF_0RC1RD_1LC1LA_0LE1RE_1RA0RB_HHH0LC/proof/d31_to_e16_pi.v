(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure.
From L3 Require lin3d14_kappa.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3d31_orbit.
Import lin3t_round lin3k_phi lin3b1_jump.
Local Open Scope nat_scope.
Lemma phiE_N P (x : N) : phiE P (N.to_nat x) = phiEN P x.
Proof.
  change (phiE P (N.to_nat x)) with (fst (phiF (FE P tE) (N.to_nat x))).
  rewrite <- phiFN_eq, N2Nat.id. reflexivity.
Qed.
Lemma phiO_N P (x : N) : phiO P (N.to_nat x) = phiON P x.
Proof.
  change (phiO P (N.to_nat x)) with (fst (phiF (FO P tE) (N.to_nat x))).
  rewrite <- phiFN_eq, N2Nat.id. reflexivity.
Qed.
End lin3d31_orbit.

Module lin3r13_psi.
Import lin3b1_jump.
Definition psi (F : fam) (s : N) : Z := (3 * Z.of_N s - Z.of_nat (cellsFN F s))%Z.
End lin3r13_psi.

Module lin3r19_jump.
Import lin3b1_jump lin3r13_psi.
Lemma cells_round_le F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  (N.of_nat (cellsFN F s) <= 3 * k + N.of_nat (cellsFN F (s - k)))%N.
Proof.
  intros HF Hs Hk.
  rewrite <- (N2Nat.id s), <- (N2Nat.id k) in *. rewrite <- Nat2N.inj_sub, !cellsFN_eq.
  rewrite maxSN_eq in Hs.
  pose proof (usedF_eq F (N.to_nat s) (N.to_nat k) HF ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem psi_mono F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N -> (psi F (s - k) <= psi F s)%Z.
Proof.
  intros HF Hs Hk. pose proof (cells_round_le F s k HF Hs Hk) as H. unfold psi.
  rewrite N2Z.inj_sub by exact Hk. apply N2Z.inj_le in H. rewrite N2Z.inj_add, N2Z.inj_mul, nat_N_Z in H.
  rewrite nat_N_Z in H. lia.
Qed.
Theorem used_psi F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  Z.of_N (usedFN F s k) = (psi F s - psi F (s - k))%Z.
Proof.
  intros HF Hs Hk. pose proof (cells_round_le F s k HF Hs Hk) as H. unfold usedFN, psi.
  rewrite N2Z.inj_sub by exact H. rewrite N2Z.inj_add, N2Z.inj_mul, !nat_N_Z, N2Z.inj_sub by exact Hk. lia.
Qed.
End lin3r19_jump.

Module lin3e16_pi.
Import lin3r_round lin3r_count lin3t_round lin3t_count lin3k_phi lin3b1_jump lin3c3_marker lin3r13_psi lin3r19_jump.
Local Open Scope Z_scope.
Fixpoint dig (X : list rt) : nat :=
  match X with [] => 0%nat | Tp :: X' => dig X' | _ :: X' => S (dig X') end.
Fixpoint pw (X : list rt) : Z * Z :=
  match X with
  | [] => (0, 1)
  | x :: X' => let '(v, w) := pw X' in
               match x with Tp => (v - w, w) | T0 => (v, -2 * w) | T1 => (v + 2 * w, -2 * w) end
  end.
Definition pos (X : list rt) : Z := fst (pw X).
Definition cntZ (X : list rt) : Z := Z.of_nat (rl X) - 3 * Z.of_nat (dig X).
Lemma pw_snd X : snd (pw X) = (-2) ^ Z.of_nat (dig X).
Proof.
  induction X as [|x X IH]; [reflexivity|]. cbn [pw dig]. destruct (pw X) as [v w]. cbn [snd] in IH.
  destruct x; cbn [snd]; rewrite ?Nat2Z.inj_succ, ?Z.pow_succ_r by lia; subst w; ring.
Qed.
Lemma pw_app X Z0 : pw (X ++ Z0) = (snd (pw Z0) * fst (pw X) + fst (pw Z0), snd (pw X) * snd (pw Z0)).
Proof.
  induction X as [|x X IH]; cbn [app pw].
  - destruct (pw Z0) as [v w]. cbn [fst snd]. f_equal; ring.
  - rewrite IH. destruct (pw X) as [v w]. destruct (pw Z0) as [v0 w0]. cbn [fst snd].
    destruct x; cbn [fst snd]; f_equal; ring.
Qed.
Lemma dig_app X Z0 : dig (X ++ Z0) = (dig X + dig Z0)%nat.
Proof. induction X as [|[] X IH]; cbn [app dig]; lia. Qed.
Lemma rl_app' X Z0 : rl (X ++ Z0) = (rl X + rl Z0)%nat.
Proof. induction X as [|x X IH]; cbn [app rl]; lia. Qed.
Lemma qf_pw X q e : qf X (q, e) = (q + cntZ X + e * fst (pw X), e * snd (pw X)).
Proof.
  unfold cntZ. induction X as [|x X IH].
  - cbn. f_equal; ring.
  - change (qf (x :: X) (q, e)) with (qstep x (qf X (q, e))). rewrite IH. cbn [pw dig rl].
    destruct (pw X) as [v w]. cbn [fst snd].
    destruct x; cbn [qstep fst snd rtl]; rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_succ; f_equal; ring.
Qed.
Lemma q3_pos X : fst (q3 X) = cntZ X + pos X.
Proof. unfold q3, pos. rewrite qf_pw. cbn [fst]. ring. Qed.
Lemma q3_snd X : snd (q3 X) = (-2) ^ Z.of_nat (dig X).
Proof. unfold q3. rewrite qf_pw. cbn [snd]. rewrite pw_snd. ring. Qed.
Lemma pow_m2_inj a b : (-2) ^ Z.of_nat a = (-2) ^ Z.of_nat b -> a = b.
Proof.
  intro H. apply (f_equal Z.abs) in H. rewrite !Z.abs_pow in H. change (Z.abs (-2)) with 2 in H.
  apply Z.pow_inj_r in H; lia.
Qed.
Lemma iterC_q k : forall X T Z0 T' u, iterC k X T = Some (Z0, T', u) -> QT Z0 T' = shiftq (-3 * Z.of_nat k) (QT X T).
Proof.
  induction k as [|k IH]; intros X T Z0 T' u H; cbn [iterC] in H.
  - inversion H; subst. unfold shiftq. destruct (QT Z0 T'). cbn. f_equal. ring.
  - destruct (roundT X T) as [[[Y T1] c]|] eqn:HR; [|discriminate].
    destruct (iterC k Y T1) as [[[Z1 T2] u1]|] eqn:HI; [|discriminate]. inversion H; subst.
    apply roundT_q in HR. apply IH in HI. rewrite HI, HR. unfold shiftq. cbn [fst snd]. f_equal. lia.
Qed.
Definition tE1 (T : tailT) : Prop := T = tE \/ T = t1.
Lemma QT_tE1 X T : tE1 T -> QT X T = q3 X.
Proof. intros [-> | ->]; reflexivity. Qed.
Theorem iterC_pos k X T Z0 u : tE1 T -> iterC k X T = Some (Z0, T, u) ->
  pos Z0 = pos X - Z.of_nat u /\ dig Z0 = dig X.
Proof.
  intros HT H. pose proof (iterC_q _ _ _ _ _ _ H) as HQ. pose proof (iterC_cells _ _ _ _ _ _ H) as HC.
  rewrite !(QT_tE1 _ _ HT) in HQ.
  pose proof (f_equal fst HQ) as H1. pose proof (f_equal snd HQ) as H2. unfold shiftq in H1, H2. cbn [fst snd] in H1, H2.
  rewrite !q3_snd in H2. apply pow_m2_inj in H2. split; [|exact H2].
  rewrite !q3_pos in H1. unfold cntZ in H1. rewrite H2 in H1. lia.
Qed.
Lemma pw_repTp k A : pw (repeat Tp k ++ A) = (fst (pw A) - Z.of_nat k * snd (pw A), snd (pw A)).
Proof.
  induction k as [|k IH]; cbn [repeat app pw].
  - destruct (pw A). cbn. f_equal; ring.
  - rewrite IH. cbn [fst snd]. rewrite Nat2Z.inj_succ. f_equal; ring.
Qed.
Lemma pw_dgt gc A : pw (dgt gc ++ T0 :: A) = (fst (pw A) - 4 * Z.of_nat gc * snd (pw A), 4 * snd (pw A)).
Proof.
  destruct gc as [|k]; cbn [dgt].
  - cbn [app pw]. destruct (pw A) as [v w]. cbn [fst snd]. f_equal; ring.
  - rewrite <- app_assoc, pw_repTp. cbn [app pw]. destruct (pw A) as [v w]. cbn [fst snd].
    rewrite Nat2Z.inj_succ. f_equal; ring.
Qed.
Lemma dig_repTp k : dig (repeat Tp k) = 0%nat.
Proof. induction k; cbn; auto. Qed.
Lemma dig_dgt gc : dig (dgt gc) = 1%nat.
Proof. destruct gc as [|k]; cbn [dgt]; [reflexivity|]. rewrite dig_app, dig_repTp. reflexivity. Qed.
Lemma rl_repTp k : rl (repeat Tp k) = k.
Proof. induction k; cbn [repeat rl rtl]; lia. Qed.
Lemma rl_dgt gc : rl (dgt gc) = (gc + 3)%nat.
Proof. destruct gc as [|k]; cbn [dgt]; [reflexivity|]. rewrite rl_app', rl_repTp. cbn. lia. Qed.
Lemma pos_mark X gc : pos (X ++ dgt gc ++ [T0]) = 4 * (pos X - Z.of_nat gc) /\
  dig (X ++ dgt gc ++ [T0]) = (dig X + 2)%nat /\ rl (X ++ dgt gc ++ [T0]) = (rl X + gc + 6)%nat.
Proof.
  unfold pos. rewrite pw_app, pw_dgt. cbn [pw fst snd].
  rewrite dig_app, dig_app, dig_dgt, !rl_app', rl_dgt. cbn [dig rl rtl]. repeat split; lia.
Qed.
Lemma pos_markD X gc : pos (X ++ dgt gc ++ [T0; T1; T0]) = 16 * (pos X - Z.of_nat gc) - 4 /\
  dig (X ++ dgt gc ++ [T0; T1; T0]) = (dig X + 4)%nat /\ rl (X ++ dgt gc ++ [T0; T1; T0]) = (rl X + gc + 13)%nat.
Proof.
  unfold pos. rewrite pw_app, pw_dgt. cbn [pw fst snd].
  rewrite dig_app, dig_app, dig_dgt, !rl_app', rl_dgt. cbn [dig rl rtl]. repeat split; lia.
Qed.
Lemma dig_dt d : dig (dt d) = 1%nat.
Proof. destruct d as [|k]; cbn [dt]; [reflexivity|]. rewrite dig_app, dig_repTp. reflexivity. Qed.
Lemma dig_enc D : dig (enc D) = length D.
Proof. induction D as [|d D IH]; [reflexivity|]. cbn [enc length]. rewrite dig_app, dig_dt, IH. reflexivity. Qed.
Theorem posO P s : (s <= 2 * LpN P)%N ->
  3 * pos (enc (phiON P s)) = 3 * psi (FO P tE) s + 8 * 4 ^ Z.of_nat (S P) + 12 * Z.of_nat P + 31.
Proof.
  intro Hs. pose proof (QO P (N.to_nat s) tE (or_introl eq_refl) ltac:(rewrite LpN_eq in Hs; lia)) as HQ.
  rewrite lin3d31_orbit.phiO_N in HQ. change (QT ?X tE) with (q3 X) in HQ. rewrite q3_pos in HQ.
  unfold cntZ in HQ. rewrite dig_enc in HQ.
  pose proof (lin3d14_kappa.len_phiO P (N.to_nat s)) as HL. rewrite lin3d31_orbit.phiO_N in HL. rewrite HL in HQ.
  unfold psi, cellsFN. cbn [phiFN fst snd tlen tc length]. rewrite Nat.add_0_r.
  rewrite N_nat_Z in HQ. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in HQ. rewrite Nat2Z.inj_succ in *. lia.
Qed.
Theorem posE P rho : (rho < LpN P)%N ->
  3 * pos (enc (phiEN P rho)) = 3 * psi (FE P tE) rho - 7 * 4 ^ Z.of_nat (S P) + 12 * Z.of_nat P + 28.
Proof.
  intro Hs. pose proof (QE P (N.to_nat rho) tE (or_introl eq_refl) ltac:(rewrite LpN_eq in Hs; lia)) as HQ.
  rewrite lin3d31_orbit.phiE_N in HQ. change (QT ?X tE) with (q3 X) in HQ. rewrite q3_pos in HQ.
  unfold cntZ in HQ. rewrite dig_enc in HQ.
  pose proof (lin3d14_kappa.len_phiE P (N.to_nat rho)) as HL. rewrite lin3d31_orbit.phiE_N in HL. rewrite HL in HQ.
  unfold psi, cellsFN. cbn [phiFN fst snd tlen tc length]. rewrite Nat.add_0_r.
  rewrite N_nat_Z in HQ. rewrite !Nat2Z.inj_add, !Nat2Z.inj_mul in HQ. rewrite Nat2Z.inj_succ in *. lia.
Qed.
Lemma digO P s : dig (enc (phiON P s)) = (2 * P + 3)%nat.
Proof. rewrite dig_enc, <- lin3d31_orbit.phiO_N. apply lin3d14_kappa.len_phiO. Qed.
Lemma digE P rho : dig (enc (phiEN P rho)) = (2 * P + 2)%nat.
Proof. rewrite dig_enc, <- lin3d31_orbit.phiE_N. apply lin3d14_kappa.len_phiE. Qed.
Theorem jumpO_pos P s k : (s <= 2 * LpN P)%N -> (k <= s)%N ->
  pos (enc (phiON P (s - k))) = pos (enc (phiON P s)) - Z.of_N (usedFN (FO P tE) s k).
Proof.
  intros Hs Hk. pose proof (used_psi (FO P tE) s k (or_introl eq_refl) Hs Hk) as HU.
  pose proof (posO P s Hs). pose proof (posO P (s - k) ltac:(lia)). lia.
Qed.
Theorem jumpE_pos P rho k : (rho < LpN P)%N -> (k <= rho)%N ->
  pos (enc (phiEN P (rho - k))) = pos (enc (phiEN P rho)) - Z.of_N (usedFN (FE P tE) rho k).
Proof.
  intros Hs Hk. pose proof (used_psi (FE P tE) rho k (or_introl eq_refl) ltac:(cbn [maxSN]; lia) Hk) as HU.
  pose proof (posE P rho Hs). pose proof (posE P (rho - k) ltac:(lia)). lia.
Qed.
Lemma jump_cells F s k : famOK F -> (s <= maxSN F)%N -> (k <= s)%N ->
  (Z.of_N (usedFN F s k) + Z.of_nat (cellsFN F s) = 3 * Z.of_N k + Z.of_nat (cellsFN F (s - k)))%Z.
Proof.
  intros HF Hs Hk. pose proof (used_psi F s k HF Hs Hk) as HU. unfold psi in HU.
  rewrite N2Z.inj_sub in HU by exact Hk. lia.
Qed.
End lin3e16_pi.
