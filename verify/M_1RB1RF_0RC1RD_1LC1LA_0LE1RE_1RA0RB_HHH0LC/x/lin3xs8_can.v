From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3d31_child lin3s7_blk lin3s7_cells lin3r14_win lin3r20_jumpc lin3e0_fastphi lin3e16_child lin3e19_land lin3e19_chain lin3e19_can lin3e28_step lin3e28_crit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma dummy0_sharp j : (0 / p4 j) mod 4 <> 3.
Proof. rewrite N.Div0.div_0_l. discriminate. Qed.
Lemma okW_Dk_sharp k0 (Hk0 : (1 <= k0)%nat) M e : N.divide (p4 (S k0)) e -> (k0 <= M)%nat -> 4 * N.of_nat M + 7 <= p4 k0 -> okW (lowW e M).
Proof.
  intros Hd HM Hs. apply (okW_low e M k0 Hk0 HM); [rewrite (digit_D e k0 Hd); lia | rewrite (lowW_D e k0 Hd); apply okW_repD | exact Hs].
Qed.
Lemma form2_sharp m pp : 1 <= pp -> 1 <= m -> ((4 * (m * pp) - 2 * pp) / pp) mod 4 = 2.
Proof.
  intros Hp Hm. replace (4 * (m * pp) - 2 * pp) with ((4 * (m - 1) + 2) * pp) by nia.
  rewrite N.div_mul by lia. rewrite N.add_comm, N.mul_comm, N.Div0.mod_add. reflexivity.
Qed.
Lemma phaseD_sharp k0 (Hk0 : (1 <= k0)%nat) d : forall q M e, q = (k0 - 1 + d)%nat -> e mod 4 = 0 -> 2 * p4 (q + 2) < 15 * e -> e < 2 * p4 (S M) ->
  N.divide (p4 (S k0)) e -> (d = O -> (e / p4 (S k0)) mod 4 = 2) -> (S k0 <= M)%nat ->
  4 * N.of_nat (M + d) + 7 <= p4 k0 ->
  ChOK (S M) (hOf M e) (lowW e M ++ [pDp]) (Gq q) (Hq q).
Proof.
  induction d as [|d IH]; intros q M e Eq H4 Hlo Hhi Hdv Hform HM Hs.
  -
    destruct (lowW_hi (M - S k0) (S k0) e) as [u Eu].
    replace (M - S k0 + S k0)%nat with M in Eu by (clear - HM; lia).
    rewrite lowW_S, (Hform eq_refl), (lowW_D e k0 Hdv) in Eu. change (pairOf 2) with pB in Eu.
    assert (Ek : k0 = S q) by (clear - Eq Hk0; lia).
    assert (Eu' : lowW e M = u ++ [pB] ++ repeat pD (S q)) by (rewrite Eu, Ek; reflexivity).
    assert (HM' : (k0 <= M)%nat) by (clear - HM; lia).
    rewrite Nat.add_0_r in Hs.
    pose proof (okW_Dk_sharp k0 Hk0 M e Hdv HM' Hs) as Hok.
    pose proof (NF_lowW e M) as HN. pose proof (lowW_length e M) as HLn.
    rewrite Eu' in Hok, HN, HLn |- *.
    apply phaseC; [exact (proj1 (proj1 (NF_app _ _) HN)) | exact Hok | exact HLn|].
    apply (dec_val M e H4 Hhi).
  - set (q' := (k0 - 1 + d)%nat). assert (Eq' : q = S q') by (unfold q'; clear - Eq; lia). clear Eq. subst q.
    replace (S q' + 2)%nat with (S (S (S q'))) in Hlo by (clear; lia).
    rewrite (pow4_S (S (S q'))) in Hlo.
    assert (Hq1 : (S k0 <= S (S q'))%nat) by (unfold q'; clear - Hk0; lia).
    assert (Hdv' : N.divide (p4 (S k0)) (4 * e - 2 * p4 (S (S q')))).
    { apply N.divide_sub_r; [apply N.divide_mul_r; exact Hdv|]. apply N.divide_mul_r. apply p4_div. exact Hq1. }
    assert (H4' : (4 * e - 2 * p4 (S (S q'))) mod 4 = 0).
    { rewrite (pow4_S (S q')) in Hlo |- *. replace (2 * (4 * p4 (S q'))) with (4 * (2 * p4 (S q'))) by (clear; lia). apply sub_mod4. clear - Hlo. lia. }
    assert (Hge : 2 * p4 (S (S q')) <= 4 * e) by (clear - Hlo; lia).
    assert (HM1 : (k0 <= S M)%nat) by (clear - HM; lia).
    assert (Hs1 : 4 * N.of_nat (S M) + 7 <= p4 k0) by (clear - Hs; lia).
    apply num_step; [exact H4 | exact Hhi | exact Hge | exact (okW_Dk_sharp k0 Hk0 (S M) _ Hdv' HM1 Hs1) |].
    apply (IH q' (S M) _ eq_refl H4').
    + replace (q' + 2)%nat with (S (S q')) by (clear; lia). clear - Hlo. lia.
    + rewrite (pow4_S (S M)). clear - Hhi. lia.
    + exact Hdv'.
    + intro Ed. assert (Eq2 : S (S q') = S k0) by (unfold q'; clear - Ed Hk0; lia).
      destruct Hdv as [m Em]. rewrite Eq2, Em.
      assert (Hm : 1 <= m).
      { destruct (N.eq_dec m 0) as [E0|E0]; [|clear - E0; lia]. rewrite E0, N.mul_0_l in Em.
        pose proof (p4_pos (S (S q'))) as Hp. clear - Em Hlo Hp. lia. }
      apply form2_sharp; [apply p4_pos | exact Hm].
    + clear - HM. lia.
    + replace (S M + d)%nat with (M + S d)%nat by (clear; lia). exact Hs.
Qed.
Section Climb2.
Variables (n k0 j : nat) (e1 : N).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= j)%nat.
Hypothesis Hn : (2 * k0 + j + 2 <= n)%nat.
Hypothesis Hsz : 8 * N.of_nat n + 7 <= p4 k0.
Hypothesis He4 : e1 mod 4 = 0.
Hypothesis Hwj : okW (lowW e1 j).
Hypothesis Hcr : Tv (lowW e1 j) + 8 * N.of_nat n + 7 <= p4 (S j).
Let phD := phaseD_sharp k0 Hk0.
Let a4' := a4 j e1 He4.
Lemma okWW_sharp t M e : InvW j e1 t e -> (j + t <= M)%nat -> (M <= 2 * n)%nat -> okW (lowW e M).
Proof.
  intros HI HM HMn. unfold InvW in HI.
  destruct (lowW_hi (M - (j + t)) (j + t) e) as [u Eu]. replace (M - (j + t) + (j + t))%nat with M in Eu by (clear - HM; lia).
  assert (Ev : lowW e (j + t) = lowW e1 j ++ repeat pD t).
  { rewrite lin3r20_jumpc.lowW_mod, HI, (lowW_shift _ j t a4'), <- lin3r20_jumpc.lowW_mod. reflexivity. }
  pose proof (NF_lowW e M) as HN. pose proof (sD_NF_bnd _ HN) as B. rewrite lowW_length in B.
  rewrite Eu, Ev in HN, B |- *. apply okW_crit2; [exact (proj1 (proj1 (NF_app _ _) HN)) | apply okW_snocD; [apply NF_lowW | exact Hwj] |].
  rewrite Tv_app, Tv_repD, repeat_length, length_app, lowW_length, repeat_length.
  replace (N.of_nat (S (j + t))) with (N.of_nat t + N.of_nat (S j)) by (clear; lia). rewrite N.pow_add_r.
  pose proof (p4_pos t) as Hp. pose proof Hcr as Hcr'. revert Hcr' B Hp.
  generalize (Tv (lowW e1 j)), (4 ^ N.of_nat (S j)), (4 ^ N.of_nat t), (sD (u ++ lowW e1 j ++ repeat pD t)).
  clear - HMn. intros T Q X D Hcr B Hp. nia.
Qed.
Lemma phaseW2_sharp d : forall t q M e, (t + d = k0)%nat -> (j + 2 * k0 <= q + t + 1)%nat -> (j + t <= M)%nat ->
  (M + q + 2 <= 2 * n)%nat ->
  e mod 4 = 0 -> 2 * p4 (q + 2) < 15 * e -> e < 2 * p4 (S M) -> InvW j e1 t e ->
  ChOK (S M) (hOf M e) (lowW e M ++ [pDp]) (Gq q) (Hq q).
Proof.
  induction d as [|d IH]; intros t q M e Et Eq EM EMq H4 Hlo Hhi HI.
  - assert (Etk : t = k0) by (clear - Et; lia). subst t.
    assert (A1 : q = (k0 - 1 + (q - (k0 - 1)))%nat) by (clear - Eq Hkj Hk0; lia).
    assert (A2 : (S k0 <= M)%nat) by (clear - EM Hkj Hk0; lia).
    assert (A3 : 4 * N.of_nat (M + (q - (k0 - 1))) + 7 <= p4 k0) by (clear - EMq Eq Hsz Hk0; lia).
    assert (A4 : (q - (k0 - 1))%nat = O -> (e / p4 (S k0)) mod 4 = 2) by (intro Z0; exfalso; clear - Z0 Eq Hkj Hk0; lia).
    apply (phD (q - (k0 - 1)) q M e A1 H4 Hlo Hhi); [| exact A4 | exact A2 | exact A3].
    unfold InvW in HI. pose proof (N.div_mod e (p4 (S (j + k0))) ltac:(pose proof (p4_pos (S (j + k0))); lia)) as ED.
    rewrite HI in ED. rewrite ED.
    apply N.divide_add_r; [apply N.divide_mul_l, p4_div; clear; lia|].
    pose proof (N.div_mod (e1 mod p4 (S j)) 4 ltac:(lia)) as E4. rewrite a4', N.add_0_r in E4. rewrite E4.
    exists (e1 mod p4 (S j) / 4). rewrite (pow4_S k0). ring.
  - destruct q as [|q']; [clear - Eq Et Hkj Hk0; lia|].
    replace (S q' + 2)%nat with (S (S (S q'))) in Hlo by (clear; lia). rewrite (pow4_S (S (S q'))) in Hlo.
    assert (H4' : (4 * e - 2 * p4 (S (S q'))) mod 4 = 0).
    { rewrite (pow4_S (S q')) in Hlo |- *. replace (2 * (4 * p4 (S q'))) with (4 * (2 * p4 (S q'))) by (clear; lia). apply sub_mod4. clear - Hlo. lia. }
    assert (Hge : 2 * p4 (S (S q')) <= 4 * e) by (clear - Hlo; lia).
    assert (Hjq : (S (j + S t) <= S (S q'))%nat) by (clear - Eq Et Hkj Hk0; lia).
    assert (HI' : InvW j e1 (S t) (4 * e - 2 * p4 (S (S q')))).
    { unfold InvW in *.
      destruct (p4_div (S (j + S t)) (S (S q')) Hjq) as [cc Ec]. rewrite Ec in Hge |- *.
      set (Mo := p4 (S (j + S t))) in *.
      assert (Hle : 2 * cc * Mo <= 4 * e) by (clear - Hge; lia).
      replace (4 * e - 2 * (cc * Mo)) with (4 * e - 2 * cc * Mo) by (clear; lia).
      rewrite <- (N.Div0.mod_add (4 * e - 2 * cc * Mo) (2 * cc) Mo).
      replace (4 * e - 2 * cc * Mo + 2 * cc * Mo) with (4 * e) by (clear - Hle; lia).
      unfold Mo. replace (S (j + S t)) with (S (S (j + t))) by (clear; lia). rewrite (pow4_S (S (j + t))).
      rewrite N.Div0.mul_mod_distr_l, HI, (pow4_S t). ring. }
    assert (B1 : (j + S t <= S M)%nat) by (clear - EM; lia).
    assert (B2 : (S M <= 2 * n)%nat) by (clear - EMq; lia).
    apply num_step; [exact H4 | exact Hhi | exact Hge | exact (okWW_sharp (S t) (S M) _ HI' B1 B2) |].
    assert (C1 : (S t + d = k0)%nat) by (clear - Et; lia).
    assert (C2 : (j + 2 * k0 <= q' + S t + 1)%nat) by (clear - Eq; lia).
    assert (C3 : (S M + q' + 2 <= 2 * n)%nat) by (clear - EMq; lia).
    apply (IH (S t) q' (S M) _ C1 C2 B1 C3 H4'); [| |exact HI'].
    + replace (q' + 2)%nat with (S (S q')) by (clear; lia). clear - Hlo. lia.
    + rewrite (pow4_S (S M)). clear - Hhi. lia.
Qed.
Theorem climb2_sharp : 2 * p4 (n - 1) < 15 * e1 -> e1 < 2 * p4 (S (S n)) ->
  okW (lowW e1 (S n)) /\ ChOK (S (S n)) (hOf (S n) e1) (lowW e1 (S n) ++ [pDp]) (Gq (n - 3)) (Hq (n - 3)).
Proof.
  intros Hlo Hhi.
  assert (I0 : InvW j e1 0 e1) by (unfold InvW; rewrite Nat.add_0_r, N.mul_1_l; reflexivity).
  assert (D1 : (j + 0 <= S n)%nat) by (clear - Hn; lia). assert (D2 : (S n <= 2 * n)%nat) by (clear - Hn Hk0; lia).
  split; [exact (okWW_sharp 0 (S n) e1 I0 D1 D2)|].
  assert (D3 : (0 + k0 = k0)%nat) by reflexivity.
  assert (D4 : (j + 2 * k0 <= n - 3 + 0 + 1)%nat) by (clear - Hn Hk0; lia).
  assert (D5 : (S n + (n - 3) + 2 <= 2 * n)%nat) by (clear - Hn Hk0; lia).
  apply (phaseW2_sharp k0 0 (n - 3) (S n) e1 D3 D4 D1 D5 He4); [|exact Hhi|exact I0].
  replace (n - 3 + 2)%nat with (n - 1)%nat by (clear - Hn Hk0; lia). exact Hlo.
Qed.
End Climb2.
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
  assert (Hpj : p4 k0 <= p4 j) by (apply N.pow_le_mono_r; [lia | clear - Hkj; lia]).
  assert (Hs4 : 4 * N.of_nat n + 7 <= p4 j) by (clear - Hsz Hpj; lia).
  assert (Hj1 : (1 <= j)%nat) by (clear - Hk0 Hkj; lia). assert (Hjn : (j <= n)%nat) by (clear - Hn; lia).
  pose proof (okW_win ea n j Hjn Hwa Hca) as Hok1.
  destruct (dec_val n ea He4 Hhi) as [Hh1 Ev1].
  assert (Hn3 : (3 <= n)%nat) by (clear - Hn Hk0 Hkj; lia).
  assert (Epn : p4 n = 4 * p4 (n - 1)).
  { replace n with (S (n - 1)) at 1 by (clear - Hn3; lia). apply pow4_S. }
  assert (Epn1 : p4 (n - 1) = 4 * p4 (n - 2)).
  { replace (n - 1)%nat with (S (n - 2)) at 1 by (clear - Hn3; lia). apply pow4_S. }
  assert (Hb4 : eb mod 4 = 0).
  { unfold eb. rewrite Epn1. replace (4 * ea + 8 - 2 * (4 * p4 (n - 2))) with (4 * (ea + 2) - 4 * (2 * p4 (n - 2))) by (clear; lia).
    apply sub_mod4. clear - Hlo Epn1. lia. }
  assert (Hblo : 2 * p4 (n - 1) < 15 * eb) by (unfold eb; revert Hlo; generalize (p4 (n - 1)); clear; intros; lia).
  assert (Hbhi : eb < 2 * p4 (S (S n))).
  { unfold eb. rewrite (pow4_S (S n)). pose proof (p4_pos (n - 2)) as Hp2. revert Hhi Epn1 Hp2.
    generalize (p4 (n - 1)), (p4 (n - 2)), (p4 (S n)). clear. intros. lia. }
  destruct (climb2_sharp n k0 j eb Hk0 Hkj Hn Hsz Hb4 Hwb Hcb Hblo Hbhi) as [Hok2 HC2].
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
    split; [rewrite EGq; pose proof (LpN_pos (n - 2)); lia|].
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
    { intro q. destruct q as [|q']; [reflexivity|]. cbn [Hq]. rewrite length_app, gapsN_len. cbn. lia. }
    rewrite LH. unfold n. clear - Hn3. unfold n in Hn3. lia. }
  rewrite EL in Ec, Hsf. exists cs, fin, sf. split; assumption.
Qed.
