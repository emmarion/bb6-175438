From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3e0_fastphi lin3e19_head lin3e22_climb lin3e68_rounds lin3e68_cert.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition PnW (m0 : nat) : nat := (92 * Lp m0 + 28)%nat.
Definition YgW (m0 : nat) : N := 80 * LpN m0 + 28.
Definition qW (m0 : nat) : nat := S (S (S m0)).
Definition sW (m0 : nat) : N := 28 * LpN m0 + 5 - N.of_nat m0.
Definition a1W (m0 : nat) : nat := ((116 * Lp m0 + 34 + m0) / 3)%nat.
Definition jW (m0 : nat) : nat := S (S (S (S (S m0)))).
Lemma Lp_ge m : (m + 1 <= Lp m)%nat.
Proof. induction m as [|m IH]; cbn [Lp]; lia. Qed.
Lemma a1W_3 m : (3 * a1W m = 116 * Lp m + 34 + m)%nat.
Proof.
  assert (H : exists k, (116 * Lp m + 34 + m = 3 * k)%nat).
  { induction m as [|m [k E]]; [exists 50%nat; reflexivity|]. exists (4 * k + 5 - m)%nat. cbn [Lp]. lia. }
  destruct H as [k E]. unfold a1W. rewrite E, (Nat.mul_comm 3 k), Nat.div_mul by lia. lia.
Qed.
Lemma p4_m0 m : 4 * 4 ^ N.of_nat m = 3 * LpN m + 1.
Proof. rewrite <- pow4_S. symmetry. apply LpN_q. Qed.
Lemma vB_eq k : 3 * valW (repeat pB k) + 2 = 2 * LpN k + 4 * N.of_nat k.
Proof.
  induction k as [|k IH]; [reflexivity|]. cbn [repeat valW offp]. rewrite repeat_length. cbn [LpN]. lia.
Qed.
Lemma valW_repB k w : 3 * valW (repeat pB k ++ w) + 2 * LpN (length w) = 3 * valW w + 2 * LpN (k + length w) + 4 * N.of_nat k.
Proof.
  induction k as [|k IH]; [cbn [repeat app Nat.add]; lia|]. cbn [repeat app valW offp Nat.add].
  rewrite length_app, repeat_length. cbn [LpN]. lia.
Qed.
Lemma valW_repD k w : valW (repeat pD k ++ w) = N.of_nat k + valW w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app valW offp]. rewrite IH. lia. Qed.
Lemma valW_repD0 k : valW (repeat pD k) = N.of_nat k.
Proof. pose proof (valW_repD k []) as H. rewrite app_nil_r in H. cbn [valW] in H. lia. Qed.
Lemma okb_repB k w : okb (repeat pB k ++ w) = okb w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app okb]. rewrite IH. apply andb_true_r. Qed.
Lemma okb_repD k w : okb (repeat pD k ++ w) = okb w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app okb]. rewrite IH. apply andb_true_r. Qed.
Lemma okb_repB0 k : okb (repeat pB k) = true.
Proof. pose proof (okb_repB k []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma okb_repD0 k : okb (repeat pD k) = true.
Proof. pose proof (okb_repD k []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma nfb_repB k w : nfb (repeat pB k ++ w) = nfb w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app nfb nfz]. exact IH. Qed.
Lemma nfb_repD k w : nfb (repeat pD k ++ w) = nfb w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app nfb nfz]. exact IH. Qed.
Lemma nfb_repB0 k : nfb (repeat pB k) = true.
Proof. pose proof (nfb_repB k []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma nfb_repD0 k : nfb (repeat pD k) = true.
Proof. pose proof (nfb_repD k []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma cells_repB k : cellsW (repeat pB k) = 2 * N.of_nat k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat cellsW ccl]. lia. Qed.
Lemma Tv_repB k w : 3 * Tv (repeat pB k ++ w) + 2 * 4 ^ N.of_nat (S (length w)) = 2 * 4 ^ N.of_nat (S (k + length w)) + 3 * Tv w.
Proof.
  induction k as [|k IH]; [cbn [repeat app Nat.add]; lia|]. cbn [repeat app Tv tdg Nat.add].
  rewrite length_app, repeat_length. rewrite (pow4_S (S (k + length w))). lia.
Qed.
Lemma Tv_repD k w : Tv (repeat pD k ++ w) = Tv w.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat app Tv tdg]. rewrite IH. lia. Qed.
Lemma Tv_repD0 k : Tv (repeat pD k) = 0.
Proof. pose proof (Tv_repD k []) as H. rewrite app_nil_r in H. exact H. Qed.
Lemma rpu1_repB k : rpu 1 (repeat pB k) = repeat pB k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn [repeat rpu phi_ plo mk]. rewrite IH. reflexivity. Qed.
Lemma pw_eqb_refl u : pw_eqb u u = true.
Proof. induction u as [|x u IH]; [reflexivity|]. cbn [pw_eqb]. rewrite Nat.eqb_refl, IH. reflexivity. Qed.
Lemma firstn_len {A} (l r : list A) : firstn (length l) (l ++ r) = l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [length app firstn]. rewrite IH. reflexivity. Qed.
Lemma rep_snoc {A} (x : A) k : repeat x k ++ [x] = repeat x (S k).
Proof. symmetry. apply repeat_cons. Qed.
Lemma blk_of w k rho : okb w = true -> length w = k -> valW w = rho -> blkN k rho = w.
Proof. intros H <- <-. exact (proj2 (okW_blk w (okb_ok w H))). Qed.
Section Cert.
Variable m0 : nat.
Local Notation n := (S (PnW m0)).
Local Notation Yg := (YgW m0).
Local Notation q := (qW m0).
Local Notation s := (sW m0).
Local Notation a1 := (a1W m0).
Local Notation j := (jW m0).
Ltac facts := pose proof (Lp_ge m0) as FLp; pose proof (a1W_3 m0) as FA; pose proof (p4_m0 m0) as FP; pose proof (LpN_eq m0) as FL.
Ltac nrm := cbn [Nat.add length LpN app]; repeat (progress (rewrite ?length_app, ?repeat_length; cbn [Nat.add length LpN app]));
            rewrite ?Nat.add_succ_r, ?Nat.add_0_r; cbn [LpN]; rewrite ?pow4_S.
Ltac spl k := match k with O => idtac | S ?k' => apply andb_true_intro; split; [spl k' | ] end.
Lemma W1 : lowW (Yg + 4) q = (pC :: repeat pB m0) ++ [pA; pD].
Proof.
  set (w := (pC :: repeat pB m0) ++ [pA; pD]).
  assert (L : length w = q) by (unfold w, qW; nrm; reflexivity).
  assert (Nw : NF w) by (apply nfb_NF; unfold w; cbn [app nfb nfz]; rewrite nfb_repB; reflexivity).
  assert (E : Yg + 4 = Tv w).
  { unfold w. cbn [app Tv tdg]. pose proof (Tv_repB m0 [pA; pD]) as H. cbn [Tv tdg] in H. revert H. nrm. facts. unfold YgW.
    change (4 ^ N.of_nat 0) with 1. lia. }
  rewrite E, <- L. apply (lowW_Tv w Nw).
Qed.
Lemma W2 : wyp Yg q = pC :: repeat pB m0.
Proof.
  unfold wyp. rewrite W1. replace (q - 2)%nat with (length (pC :: repeat pB m0)).
  - apply firstn_len.
  - cbn [length]. rewrite repeat_length. reflexivity.
Qed.
Lemma W3 : wRw Yg q = pA :: pD :: repeat pB (S (S m0)).
Proof.
  unfold wRw. rewrite W2. cbn [app]. change [pB; pB] with (repeat pB 2). rewrite <- repeat_app.
  rewrite ?Nat.add_succ_r, ?Nat.add_0_r. cbn [repeat rpu phi_ plo mk]. rewrite rpu1_repB.
  cbn [app]. rewrite rep_snoc. reflexivity.
Qed.
Lemma W4 : wQw Yg q q = pD :: repeat pB (S (S m0)).
Proof.
  unfold wQw. rewrite W3. replace (q - S q)%nat with 0%nat by lia. replace (S q - q)%nat with 1%nat by lia. reflexivity.
Qed.
Lemma VQ : 3 * valW (pD :: repeat pB (S (S m0))) = 32 * LpN m0 + 19 + 4 * N.of_nat m0.
Proof. cbn [valW offp]. pose proof (vB_eq (S (S m0))) as H. revert H. nrm. lia. Qed.
Lemma W5 : B0w q s = pB :: pB :: pC :: repeat pD (S m0).
Proof.
  unfold B0w. apply blk_of.
  - cbn [okb]. rewrite okb_repD0. reflexivity.
  - unfold qW. nrm. reflexivity.
  - cbn [valW offp]. rewrite valW_repD0. unfold sW, qW. nrm. facts. lia.
Qed.
Lemma W6 : N.of_nat (krw Yg q q s) = valW (pD :: repeat pB (S (S m0))) + 1 + s.
Proof. unfold krw. rewrite W4. lia. Qed.
Lemma W7 : urw Yg q q s = 116 * LpN m0 + 36.
Proof.
  unfold urw. rewrite W6, W5, W4. pose proof VQ as HV. cbn [cellsW ccl]. rewrite cells_repB, cells_repD.
  unfold sW. facts. lia.
Qed.
Lemma Hd : 3 * N.of_nat (n - a1 - 2 - q) = 160 * LpN m0 + 38 - 4 * N.of_nat m0.
Proof. unfold PnW, qW. facts. lia. Qed.
Lemma W8 : wmw n a1 q = pD :: repeat pB m0 ++ [pA; pDp].
Proof.
  unfold wmw. apply blk_of.
  - cbn [okb]. rewrite okb_repB. reflexivity.
  - unfold qW. nrm. reflexivity.
  - cbn [valW offp]. pose proof (valW_repB m0 [pA; pDp]) as H. pose proof Hd as HD. revert H HD. unfold qW. nrm.
    change (valW [pA; pDp]) with 17. facts. lia.
Qed.
Lemma W9 : cMw n a1 q = N.of_nat (n - a1 - 2 - q) + (2 * N.of_nat m0 + 4).
Proof. unfold cMw. rewrite W8. cbn [cellsW ccl]. rewrite cellsW_app, cells_repB. cbn [cellsW ccl]. lia. Qed.
Lemma W10 : rnd (wmw n a1 q ++ [pDp]) = (pD :: repeat pB (S (S (S m0))), false, true).
Proof.
  rewrite W8. change ((pD :: repeat pB m0 ++ [pA; pDp]) ++ [pDp]) with (pD :: (repeat pB m0 ++ [pA; pDp]) ++ [pDp]).
  rewrite <- app_assoc. change (pD :: repeat pB m0 ++ [pA; pDp] ++ [pDp]) with ((pD :: repeat pB m0) ++ [pA; pDp; pDp]).
  rewrite (rnd_app_NF (pD :: repeat pB m0) ltac:(apply nfb_NF; cbn [nfb nfz]; apply nfb_repB0) [pA; pDp; pDp] [pB; pB; pB] true eq_refl).
  cbn [app]. change [pB; pB; pB] with (repeat pB 3). rewrite <- repeat_app. rewrite ?Nat.add_succ_r, ?Nat.add_0_r. reflexivity.
Qed.
Lemma W11 : wz1w n a1 q = pD :: repeat pB (S (S (S m0))).
Proof. unfold wz1w. rewrite W10. reflexivity. Qed.
Lemma V1 : 3 * valW (pD :: repeat pB (S (S (S m0)))) = 128 * LpN m0 + 55 + 4 * N.of_nat m0.
Proof. cbn [valW offp]. pose proof (vB_eq (S (S (S m0)))) as H. revert H. nrm. lia. Qed.
Lemma W12 : wfw n a1 q 1 = pD :: pD :: pC :: repeat pD m0 ++ [pC].
Proof.
  unfold wfw. rewrite W11. apply blk_of.
  - cbn [okb]. rewrite okb_repD. reflexivity.
  - unfold qW. nrm. reflexivity.
  - cbn [valW offp]. rewrite valW_repD. pose proof V1 as HV. cbn [valW offp] in HV |- *. revert HV. nrm. facts. lia.
Qed.
Lemma W13 : uw n a1 q 1 = 116 * LpN m0 + 36.
Proof.
  unfold uw, k2w. rewrite W12, W8. cbn [cellsW ccl]. rewrite !cellsW_app, cells_repB, cells_repD. cbn [cellsW ccl]. facts. lia.
Qed.
Lemma W14 : Enw n a1 q 1 = 128 * LpN m0 + 48.
Proof.
  unfold Enw. rewrite W13, W12. cbn [Tv tdg]. rewrite Tv_repD. cbn [Tv tdg]. nrm. facts. change (4 ^ N.of_nat 0) with 1. lia.
Qed.
Lemma W15 : eww n a1 q 1 j = 2432 * LpN m0 + 816.
Proof.
  unfold eww. rewrite W14. unfold qW, jW. nrm. facts. rewrite N.mod_small; lia.
Qed.
Lemma W16 : lowW (eww n a1 q 1 j) j = pA :: pD :: repeat pB (S m0) ++ [pA; pD].
Proof.
  set (w := pA :: pD :: repeat pB (S m0) ++ [pA; pD]).
  assert (L : length w = j) by (unfold w, jW; nrm; reflexivity).
  assert (Nw : NF w) by (apply nfb_NF; unfold w; cbn [nfb nfz]; rewrite nfb_repB; reflexivity).
  assert (E : eww n a1 q 1 j = Tv w).
  { rewrite W15. unfold w. cbn [Tv tdg]. pose proof (Tv_repB (S m0) [pA; pD]) as H. cbn [Tv tdg] in H. revert H. nrm. facts.
    change (4 ^ N.of_nat 0) with 1. lia. }
  rewrite E, <- L. apply (lowW_Tv w Nw).
Qed.
Theorem certW_m : certWB (PnW m0) Yg q q s a1 q 1 j j = true.
Proof.
  unfold certWB. cbv zeta. spl 35%nat.
  - apply Nat.leb_le. unfold PnW. lia.
  - apply N.eqb_eq. unfold YgW. replace (80 * LpN m0 + 28 + 4) with ((20 * LpN m0 + 8) * 4) by lia. apply N.Div0.mod_mul.
  - apply N.ltb_lt. unfold YgW, qW. nrm. facts. lia.
  - reflexivity.
  - apply Nat.leb_le. unfold PnW, qW. facts. lia.
  - apply Nat.leb_le. unfold PnW, qW. facts. lia.
  - rewrite W1, W2. apply pw_eqb_refl.
  - rewrite W3. replace (S q - q)%nat with 1%nat by lia. reflexivity.
  - rewrite W2. cbn [app okb]. rewrite okb_repB. reflexivity.
  - rewrite W4. cbn [okb]. rewrite okb_repB0. reflexivity.
  - apply N.leb_le. unfold sW, qW. nrm. facts. lia.
  - apply N.leb_le. unfold sW, qW, PnW. nrm. facts. lia.
  - rewrite W5. cbn [nfb nfz]. apply nfb_repD0.
  - apply N.leb_le. rewrite W7. unfold PnW. facts. lia.
  - apply Nat.leb_le. facts. lia.
  - apply Nat.leb_le. unfold PnW, qW. facts. lia.
  - apply N.leb_le. pose proof Hd as HD. revert HD. unfold qW. nrm. facts. lia.
  - apply N.eqb_eq. rewrite W9, W7, W5. pose proof Hd as HD. cbn [Tv tdg]. rewrite Tv_repD0. revert HD. unfold qW. nrm.
    unfold PnW. facts. lia.
  - rewrite W10. reflexivity.
  - rewrite W11. cbn [okb]. rewrite okb_repB0. reflexivity.
  - rewrite W11. cbn [nfb nfz]. apply nfb_repB0.
  - rewrite W11. apply Nat.eqb_eq. cbn [length]. rewrite repeat_length. reflexivity.
  - apply N.leb_le. rewrite W11. pose proof V1 as HV. facts. lia.
  - rewrite W12. cbn [nfb nfz]. rewrite nfb_repD. reflexivity.
  - apply N.leb_le. rewrite W11. pose proof V1 as HV. unfold qW, PnW. nrm. facts. lia.
  - apply N.leb_le. rewrite W13. unfold PnW. facts. lia.
  - apply N.eqb_eq. rewrite W14. replace (128 * LpN m0 + 48) with ((32 * LpN m0 + 12) * 4) by lia. apply N.Div0.mod_mul.
  - apply Nat.leb_le. unfold qW, jW. lia.
  - apply Nat.leb_le. unfold PnW, jW. facts. lia.
  - apply N.ltb_lt. rewrite W14. unfold jW. nrm. facts. lia.
  - rewrite W16. cbn [okb]. rewrite okb_repB. apply andb_true_intro. split; [reflexivity|]. apply N.leb_le.
    cbn [valW offp]. pose proof (valW_repB (S m0) [pA; pD]) as H. revert H. nrm. change (valW [pA; pD]) with 18. facts. lia.
  - apply N.leb_le. rewrite W16.
    assert (E : Tv (pA :: pD :: repeat pB (S m0) ++ [pA; pD]) = 2432 * LpN m0 + 816).
    { cbn [Tv tdg]. pose proof (Tv_repB (S m0) [pA; pD]) as H. cbn [Tv tdg] in H. revert H. nrm. facts.
      change (4 ^ N.of_nat 0) with 1. lia. }
    rewrite E. unfold PnW, jW. nrm. facts. lia.
  - reflexivity.
  - apply Nat.leb_le. lia.
  - apply Nat.leb_le. unfold PnW, jW. facts. lia.
  - apply N.leb_le. unfold PnW, jW. nrm. facts. lia.
Qed.
End Cert.
Theorem certW_all m0 : certWB (PnW m0) (YgW m0) (qW m0) (qW m0) (sW m0) (a1W m0) (qW m0) 1 (jW m0) (jW m0) = true.
Proof. exact (certW_m m0). Qed.
