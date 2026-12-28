(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c4_to_r14_win d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e19_to_e29_pass e9_to_e16_pi.
From L3 Require lin3e19_can.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope N_scope.

Module lin3e28_crit.
Import lin3s7_blk lin3r14_win lin3r20_jumpc lin3e19_can.
Lemma okW_win e n j : (j <= n)%nat -> okW (lowW e j) -> Tv (lowW e j) + 4 * N.of_nat n + 7 <= 4 ^ N.of_nat (S j) ->
  okW (lowW e n).
Proof.
  intros Hjn Hok Hs.
  destruct (lowW_hi (n - j) j e) as [u Eu]. replace (n - j + j)%nat with n in Eu by lia.
  pose proof (NF_lowW e n) as HN. pose proof (sD_NF_bnd _ HN) as B. rewrite lowW_length in B.
  rewrite Eu in HN, B |- *. apply okW_crit2; [exact (proj1 (proj1 (NF_app _ _) HN)) | exact Hok |]. rewrite lowW_length. lia.
Qed.
Definition crB (n j : nat) (e : N) : bool := okb (lowW e j) && (Tv (lowW e j) + 8 * N.of_nat n + 7 <=? 4 ^ N.of_nat (S j)).
Lemma crB_spec n j e : crB n j e = true -> okW (lowW e j) /\ Tv (lowW e j) + 8 * N.of_nat n + 7 <= 4 ^ N.of_nat (S j).
Proof. unfold crB. intro H. apply andb_prop in H as [H1 H2]. split; [exact (okb_ok _ H1) | apply N.leb_le; exact H2]. Qed.
Definition crB4 (n j : nat) (e : N) : bool := okb (lowW e j) && (Tv (lowW e j) + 4 * N.of_nat n + 7 <=? 4 ^ N.of_nat (S j)).
Lemma crB4_spec n j e : crB4 n j e = true -> okW (lowW e j) /\ Tv (lowW e j) + 4 * N.of_nat n + 7 <= 4 ^ N.of_nat (S j).
Proof. unfold crB4. intro H. apply andb_prop in H as [H1 H2]. split; [exact (okb_ok _ H1) | apply N.leb_le; exact H2]. Qed.
End lin3e28_crit.

Module lin3xs8_can.
(* the second climb: both lin3e31_child and tail_ex_sharp below use it *)
Import lin3k_phi lin3b1_jump lin3d31_child lin3s7_blk lin3s7_cells lin3r14_win lin3r20_jumpc lin3e0_fastphi lin3e16_child lin3e19_land lin3e19_chain
 lin3e19_can lin3e28_step lin3e28_crit.
Section Climb3.
Variables (n k0 j : nat) (e1 : N).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= j)%nat.
Hypothesis Hn : (2 * k0 + j + 2 <= n)%nat.
Hypothesis Hsz : 8 * N.of_nat n + 7 <= p4 k0.
Hypothesis He4 : e1 mod 4 = 0.
Hypothesis Hwj : okW (lowW e1 j).
Hypothesis Hcr : Tv (lowW e1 j) + 4 * N.of_nat n + 15 <= p4 (S j).
Let a4' := a4 j e1 He4.
Lemma okWW3 t M e : InvW j e1 t e -> (j + t <= M)%nat -> (M <= S n + t)%nat -> okW (lowW e M).
Proof.
  intros HI HM HMn. unfold InvW in HI.
  destruct (lowW_hi (M - (j + t)) (j + t) e) as [u Eu]. replace (M - (j + t) + (j + t))%nat with M in Eu by (clear - HM; lia).
  assert (Ev : lowW e (j + t) = lowW e1 j ++ repeat pD t).
  { rewrite lin3r20_jumpc.lowW_mod, HI, (lowW_shift _ j t a4'), <- lin3r20_jumpc.lowW_mod. reflexivity. }
  pose proof (NF_lowW e M) as HN. pose proof (sD_NF_bnd _ HN) as B. rewrite lowW_length in B.
  rewrite Eu, Ev in HN, B |- *. apply okW_crit2; [exact (proj1 (proj1 (NF_app _ _) HN)) | apply okW_snocD; [apply NF_lowW | exact Hwj] |].
  rewrite Tv_app, Tv_repD, repeat_length, length_app, lowW_length, repeat_length.
  replace (N.of_nat (S (j + t))) with (N.of_nat t + N.of_nat (S j)) by (clear; lia). rewrite N.pow_add_r.
  assert (Hpt : N.of_nat t + 1 <= 4 ^ N.of_nat t).
  { pose proof (N.pow_gt_lin_r 4 (N.of_nat t) ltac:(clear;lia)). lia. }
  pose proof Hcr as Hcr'. revert Hcr' B Hpt.
  generalize (Tv (lowW e1 j)), (4 ^ N.of_nat (S j)), (4 ^ N.of_nat t), (sD (u ++ lowW e1 j ++ repeat pD t)).
  clear - HMn. intros T Q X D Hcr B Hp.
  nia.
Qed.
Theorem climb3 : 2 * p4 (n - 1) < 15 * e1 -> e1 < 2 * p4 (S (S n)) ->
  okW (lowW e1 (S n)) /\ ChOK (S (S n)) (hOf (S n) e1) (lowW e1 (S n) ++ [pDp]) (Gq (n - 3)) (Hq (n - 3)).
Proof.
  intros Hlo Hhi. apply (climbG n k0 j e1 (S n) Hk0 Hkj Hsz He4); try (clear - Hn Hk0; lia); [|replace (n - 3 + 2)%nat with (n - 1)%nat by (clear - Hn Hk0; lia); exact Hlo|exact Hhi].
  intros t M e Ht EM HI. apply (okWW3 t M e HI); clear - Ht EM Hn; lia.
Qed.
End Climb3.
Theorem tail_ex_sharp P k0 j ea : let n := S P in let eb := 4 * ea + 8 - 2 * p4 (n - 1) in
  (1 <= k0)%nat -> (k0 <= j)%nat -> (2 * k0 + j + 2 <= n)%nat -> 8 * N.of_nat n + 7 <= p4 k0 ->
  ea mod 4 = 0 -> 8 * p4 (n - 1) < 15 * (ea + 2) -> ea < 2 * p4 (S n) ->
  okW (lowW ea j) -> Tv (lowW ea j) + 4 * N.of_nat n + 7 <= p4 (S j) ->
  okW (lowW eb j) -> Tv (lowW eb j) + 8 * N.of_nat n + 7 <= p4 (S j) ->
  forall s0 h0 W0 G, OSt n h0 W0 s0 -> 1 <= G -> ea + G + 4 * nfrz W0 = Tv W0 + hvO n h0 ->
  exists cs fin sf, chainb n s0 G (gapsN (P - 1) ++ [6]) cs fin = Some ((2 * P + 3)%nat, sf, 4%nat) /\
                    sf <= 2 * LpN (2 * P + 3).
Proof.
  intros n eb Hk0 Hkj Hn Hsz He4 Hlo Hhi Hwa Hca Hwb Hcb s0 h0 W0 G HS HG EV.
  assert (Hj1 : (1 <= j)%nat) by (clear - Hk0 Hkj; lia). assert (Hjn : (j <= n)%nat) by (clear - Hn; lia).
  pose proof (okW_win ea n j Hjn Hwa Hca) as Hok1.
  destruct (dec_val n ea He4 Hhi) as [Hh1 Ev1].
  assert (Hn3 : (3 <= n)%nat) by (clear - Hn Hk0 Hkj; lia).
  assert (Epn1 : p4 (n - 1) = 4 * p4 (n - 2)).
  { replace (n - 1)%nat with (S (n - 2)) at 1 by (clear - Hn3; lia). apply pow4_S. }
  assert (Hb4 : eb mod 4 = 0).
  { unfold eb. rewrite Epn1. replace (4 * ea + 8 - 2 * (4 * p4 (n - 2))) with (4 * (ea + 2) - 4 * (2 * p4 (n - 2))) by (clear; lia).
    apply sub_mod4. clear - Hlo Epn1. lia. }
  assert (Hblo : 2 * p4 (n - 1) < 15 * eb) by (unfold eb; revert Hlo; generalize (p4 (n - 1)); clear; intros; lia).
  assert (Hbhi : eb < 2 * p4 (S (S n))).
  { unfold eb. rewrite (pow4_S (S n)). pose proof (p4_pos (n - 2)) as Hp2. revert Hhi Epn1 Hp2.
    generalize (p4 (n - 1)), (p4 (n - 2)), (p4 (S n)). clear. intros. lia. }
  destruct (climb3 n k0 j eb Hk0 Hkj Hn Hsz Hb4 Hwb ltac:(clear - Hcb Hn3; lia) Hblo Hbhi) as [Hok2 HC2].
  destruct (dec_val (S n) eb Hb4 Hbhi) as [Hh2 Ev2].
  assert (EG : gapsN (P - 1) ++ [6] = Gq (n - 2) :: Hq (n - 2)).
  { rewrite <- Hq_S. unfold n. clear - Hn3. destruct P as [|P']; [exfalso; unfold n in Hn3; lia|].
    replace (S (S P') - 2)%nat with P' by lia. replace (S P' - 1)%nat with P' by lia. reflexivity. }
  rewrite EG.
  assert (EH : Hq (n - 2) = Gq (n - 3) :: Hq (n - 3)).
  { replace (n - 2)%nat with (S (n - 3)) by (clear - Hn3; lia). apply Hq_S. }
  assert (HC : ChOK (S n) (hOf n ea) (lowW ea n ++ [pC]) (Gq (n - 2)) (Hq (n - 2))).
  { rewrite EH. cbn [ChOK]. exists (hOf (S n) eb), (lowW eb (S n)).
    split; [apply NF_lowW|]. split; [exact Hok2|]. split; [apply lowW_length|]. split; [exact Hh2|].
    assert (EGq : Gq (n - 2) = 6 * LpN (n - 2)).
    { replace (n - 2)%nat with (S (n - 3)) by (clear - Hn3 Hn Hk0 Hkj; lia). reflexivity. }
    pose proof (LpN_q (n - 2)) as HL. replace (S (n - 2)) with (n - 1)%nat in HL by (clear - Hn3; lia).
    split; [rewrite EGq; pose proof (LpN_pos (n - 2)); (clear - Epn1 Ev1 HL Hb4 He4 Hj1 Hn3 eb n; lia)|].
    split; [|exact HC2].
    assert (Hnf : nfrz (lowW ea n ++ [pC]) = 0).
    { apply nfrz_NF. apply NF_app. split; [apply NF_lowW | repeat constructor]. }
    rewrite Hnf, (hvO_S n (hOf n ea)), Tv_app. cbn [length Tv tdg]. change (4 ^ N.of_nat 1) with 4.
    rewrite EGq. assert (Eeb : eb = 4 * ea + 8 - 2 * p4 (n - 1)) by reflexivity.
    clear - Ev1 Ev2 HL Eeb Hlo. lia. }
  destruct (chain0_ex n s0 h0 W0 G (Gq (n - 2)) (Hq (n - 2)) (hOf n ea) (lowW ea n) HS (NF_lowW _ _) Hok1
              (lowW_length _ _) Hh1 HG ltac:(clear - EV Ev1; lia) HC) as (cs & fin & sf & Ec & Hsf).
  assert (EL : (n + length (Hq (n - 2)) + 3 = 2 * P + 3)%nat).
  { rewrite EH. cbn [length].
    assert (LH : forall q, length (Hq q) = q).
    { intro q. destruct q as [|q']; [reflexivity|]. cbn [Hq]. rewrite length_app, gapsN_len. cbn. (clear; lia). }
    rewrite LH. unfold n. clear - Hn3. unfold n in Hn3. lia. }
  rewrite EL in Ec, Hsf. exists cs, fin, sf. split; assumption.
Qed.
End lin3xs8_can.
