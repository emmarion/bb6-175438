From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3e0_fastphi lin3s7_blk.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Theorem okW_crit2 u v : NF u -> okW v ->
  Tv v + sD (u ++ v) + 7 <= 4 ^ N.of_nat (S (length v)) -> okW (u ++ v).
Proof.
  intros Hn Hok.
  induction u as [|y u IH]; intro Hs; [exact Hok|].
  inversion Hn as [|? ? Hy Hn']; subst.
  cbn [app okW]. split.
  - apply IH; [exact Hn'|]. pose proof (sD_suffix [y] (u ++ v)). cbn [app] in *. lia.
  - destruct y; try exact I; cbn in Hy; try discriminate.
    pose proof (T_rel (u ++ v)) as ET.
    rewrite Tv_app in ET.
    rewrite pow4_S in Hs.
    set (A := 4 ^ N.of_nat (length v)) in *.
    set (B := 4 ^ N.of_nat (S (length u))).
    pose proof (Tv_bnd u) as Hu. fold B in Hu.
    pose proof (sD_suffix [pA] (u ++ v)) as Hs2. cbn [app sD dlt] in Hs, Hs2.
    pose proof (LpN_q (length (u ++ v))) as HL.
    rewrite length_app in HL.
    replace (N.of_nat (S (length u + length v))) with (N.of_nat (S (length u)) + N.of_nat (length v)) in HL by lia.
    rewrite N.pow_add_r in HL. fold A B in HL.
    rewrite length_app.
    assert (A * Tv u + 4 * A <= B * A) by nia.
    lia.
Qed.
From L3 Require Import lin3r14_win lin3r20_jumpc lin3e19_can.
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
