From L3 Require Import c6_to_m1_ucert d40_to_r20_jumpc e17_to_e19_step e19_chain_to_chain.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3b1_jump lin3s7_blk lin3r14_win lin3e0_fastphi lin3e16_child lin3e17_abs.
Import lin3k_phi lin3b1_jump lin3d31_child lin3s7_blk lin3r14_win lin3r20_jumpc lin3e0_fastphi lin3e16_child lin3e17_abs lin3e19_land lin3e19_step
 lin3e19_chain.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Notation p4 k := (4 ^ N.of_nat k).
Lemma p4_pos k : 1 <= p4 k.
Proof. pose proof (N.pow_nonzero 4 (N.of_nat k) ltac:(lia)). lia. Qed.
Lemma p4_add a b : p4 (a + b) = p4 a * p4 b.
Proof. rewrite Nat2N.inj_add, N.pow_add_r. reflexivity. Qed.
Lemma p4_div a b : (a <= b)%nat -> N.divide (p4 a) (p4 b).
Proof. intro H. exists (p4 (b - a)). rewrite <- p4_add. f_equal. lia. Qed.
Lemma lowW_hi a k e : exists u, lowW e (a + k) = u ++ lowW e k.
Proof.
  induction a as [|a [u IH]]; [exists (@nil ps); reflexivity|].
  exists (pairOf ((e / p4 (S (a + k))) mod 4) :: u). cbn [Nat.add]. rewrite lowW_S, IH. reflexivity.
Qed.
Lemma pairOf_nA d : d < 4 -> d <> 3 -> pairOf d <> pA.
Proof.
  intros H H3. unfold pairOf.
  destruct (N.eqb_spec d 0); [discriminate|]. destruct (N.eqb_spec d 1); [discriminate|].
  destruct (N.eqb_spec d 2); [discriminate|]. lia.
Qed.
Theorem okW_low e N k : (1 <= k)%nat -> (k <= N)%nat -> (e / p4 k) mod 4 <> 3 -> okW (lowW e k) ->
  4 * N.of_nat N + 7 <= p4 k -> okW (lowW e N).
Proof.
  intros Hk HkN Hd Hok Hsz.
  destruct (lowW_hi (N - k) k e) as [u Eu]. replace (N - k + k)%nat with N in Eu by lia.
  destruct k as [|k]; [lia|]. rewrite lowW_S in Eu, Hok.
  rewrite Eu. apply okW_crit.
  - rewrite <- Eu. apply NF_lowW.
  - exact Hok.
  - apply pairOf_nA; [apply N.mod_lt; lia | exact Hd].
  - rewrite lowW_length. pose proof (sD_NF_bnd (lowW e N) (NF_lowW e N)) as B. rewrite lowW_length, Eu in B. lia.
Qed.
Lemma lowW_0 k : lowW 0 k = repeat pD k.
Proof. induction k as [|k IH]; [reflexivity|]. rewrite lowW_S, IH. reflexivity. Qed.
Lemma lowW_D e k : N.divide (p4 (S k)) e -> lowW e k = repeat pD k.
Proof.
  intros [m ->]. rewrite lin3r20_jumpc.lowW_mod, N.Div0.mod_mul. apply lowW_0.
Qed.
Lemma okW_repD k : okW (repeat pD k).
Proof. induction k as [|k IH]; [exact I|]. cbn [repeat okW]. split; [exact IH | exact I]. Qed.
Lemma digit_D e k : N.divide (p4 (S k)) e -> (e / p4 k) mod 4 = 0.
Proof.
  intros [m ->]. rewrite pow4_S. replace (m * (4 * p4 k)) with (m * 4 * p4 k) by lia.
  rewrite N.div_mul by (pose proof (p4_pos k); lia). apply N.Div0.mod_mul.
Qed.
Lemma lowW_shift a j t : a mod 4 = 0 -> lowW (p4 t * a) (j + t) = lowW a j ++ repeat pD t.
Proof.
  intro Ha. induction t as [|t IH].
  - rewrite N.mul_1_l, Nat.add_0_r, app_nil_r. reflexivity.
  - rewrite pow4_S, <- N.mul_assoc, Nat.add_succ_r, lowW_snoc.
    assert (E : (p4 t * a) mod 4 = 0).
    { rewrite N.Div0.mul_mod, Ha, N.mul_0_r. reflexivity. }
    rewrite E. replace (4 * (p4 t * a / 4)) with (p4 t * a)
      by (pose proof (N.div_mod (p4 t * a) 4 ltac:(clear;lia)); (clear - E H Ha;lia)).
    rewrite IH, <- app_assoc. f_equal. change [pairOf 0] with [pD]. rewrite <- repeat_cons. reflexivity.
Qed.
Lemma NF_repD t : NF (repeat pD t).
Proof. induction t; [constructor|]. constructor; [reflexivity|assumption]. Qed.
Lemma okW_snocD w t : NF w -> okW w -> okW (w ++ repeat pD t).
Proof.
  intros Hn Hok. induction t as [|t IH]; [rewrite app_nil_r; exact Hok|].
  cbn [repeat]. rewrite repeat_cons, app_assoc. apply snoc_ok; [exact IH | apply NF_app; split; [exact Hn | apply NF_repD] | auto].
Qed.
Definition hOf (M : nat) (e : N) : N := 1 - e / p4 (S M).
Lemma dec_val M e : e mod 4 = 0 -> e < 2 * p4 (S M) ->
  (hOf M e = 0 \/ hOf M e = 1) /\ Tv (lowW e M) + hvO M (hOf M e) = e.
Proof.
  intros H4 Hlt. pose proof (p4_pos (S M)) as Hp.
  pose proof (Tv_lowW e M) as ET. rewrite H4, N.add_0_r in ET.
  pose proof (N.div_mod e (p4 (S M)) ltac:(lia)) as ED.
  assert (Hq : e / p4 (S M) < 2) by (apply N.Div0.div_lt_upper_bound; (clear - Hlt;lia)).
  unfold hOf, hvO. set (d := e / p4 (S M)) in *. set (pp := p4 (S M)) in *.
  assert (C : d = 0 \/ d = 1) by (clear - Hq d;lia).
  destruct C as [C|C]; rewrite C in *; (split; [(first [clear - C ED H4 Hp Hq d pp; (clear - C; lia) | clear - C ED Hp Hq d pp; lia | lia])|]); rewrite ET; (clear - C ED pp; lia).
Qed.
Lemma hvO_S M h : hvO (S M) h = 4 * hvO M h.
Proof. unfold hvO. rewrite (pow4_S (S M)). lia. Qed.
Lemma Tv_repD t : Tv (repeat pD t) = 0.
Proof. induction t as [|t IH]; [reflexivity|]. cbn [repeat Tv tdg]. rewrite IH. lia. Qed.
Lemma valW_le4 b : (1 <= b)%nat ->
  valW ([pC; pA; pB] ++ repeat pD (b - 1)) <= 4 * valW ([pB] ++ repeat pD b).
Proof.
  intro Hb. pose proof (T_rel ([pC; pA; pB] ++ repeat pD (b - 1))) as E1. pose proof (T_rel ([pB] ++ repeat pD b)) as E2.
  rewrite Tv_app, sD_app, Tv_repD, sD_rep, repeat_length in E1, E2.
  cbn [Tv sD tdg dlt length] in E1, E2.
  destruct b as [|b]; [lia|]. replace (S b - 1)%nat with b in * by lia.
  rewrite !pow4_S in *. change (4 ^ N.of_nat 0) with 1 in *. pose proof (p4_pos b). lia.
Qed.
Definition Gq (q : nat) : N := match q with O => 6 | S _ => 6 * LpN q end.
Definition Hq (q : nat) : list N := match q with O => [] | S q' => gapsN q' ++ [6] end.
Theorem phaseC q : forall P h u, NF u -> okW (u ++ [pB] ++ repeat pD (S q)) -> length (u ++ [pB] ++ repeat pD (S q)) = P ->
  (h = 0 \/ h = 1) -> ChOK (S P) h ((u ++ [pB] ++ repeat pD (S q)) ++ [pDp]) (Gq q) (Hq q).
Proof.
  induction q as [|q IH]; intros P h u Hu Hok Hl Hh.
  - cbn [Gq Hq ChOK repeat]. split; [reflexivity|]. exists u. split; [exact Hu|]. rewrite <- !app_assoc. reflexivity.
  - set (w := u ++ [pB] ++ repeat pD (S (S q))) in *.
    set (w' := (u ++ [pC; pA]) ++ [pB] ++ repeat pD (S q)).
    assert (Ew' : w' = u ++ [pC; pA; pB] ++ repeat pD (S (S q) - 1)).
    { unfold w'. rewrite <- app_assoc. replace (S (S q) - 1)%nat with (S q) by lia. reflexivity. }
    assert (Hn' : NF w').
    { unfold w'. apply NF_app; split; [apply NF_app; split; [exact Hu | repeat constructor]|].
      apply NF_app; split; [repeat constructor | apply NF_repD]. }
    assert (Hn : NF w).
    { unfold w. apply NF_app; split; [exact Hu|]. apply NF_app; split; [repeat constructor | apply NF_repD]. }
    assert (Hok' : okW w').
    { rewrite Ew'. apply (okW_xfer 4 u Hu ([pB] ++ repeat pD (S (S q)))); [lia| | |exact Hok|].
      - rewrite !length_app, !repeat_length. cbn [length]. replace (3 + (S (S q) - 1))%nat with (S (1 + S (S q))) by lia.
        rewrite LpN_S. lia.
      - apply valW_le4. lia.
      - cbn [app okW]. replace (S (S q) - 1)%nat with (S q) by lia. cbn [repeat].
        assert (O1 : okW (pD :: repeat pD q)) by exact (okW_repD (S q)).
        split; [split; [split; [exact O1 | exact I]|] | exact I].
        cbn [valW length]. rewrite !repeat_length.
        pose proof (okW_blk (pD :: repeat pD q) O1) as [B _]. cbn [length] in B. rewrite repeat_length in B.
        cbn [valW] in B. rewrite repeat_length in B. rewrite !LpN_S in *. cbn [offp] in *. pose proof (LpN_pos q). lia. }
    assert (Hl' : length w' = S P).
    { unfold w', w in *. rewrite !length_app, !repeat_length in *. cbn [length] in *. lia. }
    assert (EG : Gq (S q) = 6 * LpN (S q)) by reflexivity.
    assert (EH : Hq (S q) = Gq q :: Hq q).
    { cbn [Hq]. destruct q as [|q']; [reflexivity|]. rewrite gapsN_S. reflexivity. }
    rewrite EG, EH. cbn [ChOK]. exists h, w'.
    split; [exact Hn'|]. split; [exact Hok'|]. split; [exact Hl'|]. split; [exact Hh|].
    split; [pose proof (LpN_pos (S q)); lia|].
    split; [|exact (IH (S P) h (u ++ [pC; pA]) ltac:(apply NF_app; split; [exact Hu | repeat constructor]) Hok' Hl' Hh)].
    rewrite (nfrz_Dp w Hn), hvO_S, Tv_app. cbn [length Tv tdg]. change (4 ^ N.of_nat 1) with 4.
    assert (ET : Tv w' + 2 * p4 (S (S q)) = 4 * Tv w).
    { unfold w', w. rewrite !Tv_app, !Tv_repD, !length_app, !repeat_length. cbn [Tv tdg length].
      rewrite !pow4_S. change (4 ^ N.of_nat 0) with 1. pose proof (p4_pos q). lia. }
    pose proof (LpN_q (S q)) as HL. lia.
Qed.
Lemma Hq_S q : Hq (S q) = Gq q :: Hq q.
Proof. cbn [Hq]. destruct q as [|q']; [reflexivity|]. rewrite gapsN_S. reflexivity. Qed.
Lemma sub_mod4 e x : 4 * x <= 4 * e -> (4 * e - 4 * x) mod 4 = 0.
Proof. intros _. rewrite <- N.mul_sub_distr_l, N.mul_comm. apply N.Div0.mod_mul. Qed.
Lemma num_step M e q' : e mod 4 = 0 -> e < 2 * p4 (S M) -> 2 * p4 (S (S q')) <= 4 * e ->
  okW (lowW (4 * e - 2 * p4 (S (S q'))) (S M)) ->
  ChOK (S (S M)) (hOf (S M) (4 * e - 2 * p4 (S (S q')))) (lowW (4 * e - 2 * p4 (S (S q'))) (S M) ++ [pDp]) (Gq q') (Hq q') ->
  ChOK (S M) (hOf M e) (lowW e M ++ [pDp]) (Gq (S q')) (Hq (S q')).
Proof.
  intros H4 Hlt Hge Hok HC. set (e' := 4 * e - 2 * p4 (S (S q'))) in *.
  assert (H4' : e' mod 4 = 0).
  { unfold e'. rewrite (pow4_S (S q')). replace (2 * (4 * p4 (S q'))) with (4 * (2 * p4 (S q'))) by lia.
    apply sub_mod4. rewrite (pow4_S (S q')) in Hge. lia. }
  assert (Hlt' : e' < 2 * p4 (S (S M))) by (rewrite (pow4_S (S M)); unfold e'; lia).
  destruct (dec_val M e H4 Hlt) as [Hh Ev]. destruct (dec_val (S M) e' H4' Hlt') as [Hh' Ev'].
  rewrite Hq_S. cbn [ChOK]. exists (hOf (S M) e'), (lowW e' (S M)).
  split; [apply NF_lowW|]. split; [exact Hok|]. split; [apply lowW_length|]. split; [exact Hh'|].
  split; [cbn [Gq]; pose proof (LpN_pos (S q')); (clear - H e';lia)|]. split; [|exact HC].
  rewrite (nfrz_Dp _ (NF_lowW e M)), (hvO_S M (hOf M e)), Tv_app. cbn [length Tv tdg Gq]. change (4 ^ N.of_nat 1) with 4.
  pose proof (LpN_q (S q')) as HL. assert (Ee : e' = 4 * e - 2 * p4 (S (S q'))) by reflexivity. clear - Ee Ev Ev' H4 H4' HL Hge e';lia.
Qed.
(* The climb for every start length M0 and every q; Hok: the words on the way are legal. climb_ok below and lin3xs8_can.climb3 are its instances. *)
Section ClimbG.
Variables (n k0 j : nat) (e1 : N) (M0 : nat).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= j)%nat.
Hypothesis Hsz : 8 * N.of_nat n + 7 <= p4 k0.
Hypothesis He4 : e1 mod 4 = 0.
Lemma okW_Dk M e : N.divide (p4 (S k0)) e -> (k0 <= M)%nat -> 4 * N.of_nat M + 7 <= p4 k0 -> okW (lowW e M).
Proof.
  intros Hd HM Hs. apply (okW_low e M k0 Hk0 HM); [rewrite (digit_D e k0 Hd); lia | rewrite (lowW_D e k0 Hd); apply okW_repD | exact Hs].
Qed.
Lemma form2 m pp : 1 <= pp -> 1 <= m -> ((4 * (m * pp) - 2 * pp) / pp) mod 4 = 2.
Proof.
  intros Hp Hm. replace (4 * (m * pp) - 2 * pp) with ((4 * (m - 1) + 2) * pp) by (clear - Hm Hp; nia).
  rewrite N.div_mul by lia. rewrite N.add_comm, N.mul_comm, N.Div0.mod_add. reflexivity.
Qed.
Lemma phaseD d : forall q M e, q = (k0 - 1 + d)%nat -> e mod 4 = 0 -> 2 * p4 (q + 2) < 15 * e -> e < 2 * p4 (S M) ->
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
    pose proof (okW_Dk M e Hdv HM' Hs) as Hok.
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
    apply num_step; [exact H4 | exact Hhi | exact Hge | exact (okW_Dk (S M) _ Hdv' HM1 Hs1) |].
    apply (IH q' (S M) _ eq_refl H4').
    + replace (q' + 2)%nat with (S (S q')) by (clear; lia). clear - Hlo. lia.
    + rewrite (pow4_S (S M)). clear - Hhi. lia.
    + exact Hdv'.
    + intro Ed. assert (Eq2 : S (S q') = S k0) by (unfold q'; clear - Ed Hk0; lia).
      destruct Hdv as [m Em]. rewrite Eq2, Em.
      assert (Hm : 1 <= m).
      { destruct (N.eq_dec m 0) as [E0|E0]; [|clear - E0; lia]. rewrite E0, N.mul_0_l in Em.
        pose proof (p4_pos (S (S q'))) as Hp. clear - Em Hlo Hp. lia. }
      apply form2; [apply p4_pos | exact Hm].
    + clear - HM. lia.
    + replace (S M + d)%nat with (M + S d)%nat by (clear; lia). exact Hs.
Qed.
Definition InvW (t : nat) (e : N) : Prop := e mod p4 (S (j + t)) = p4 t * (e1 mod p4 (S j)).
Lemma a4 : (e1 mod p4 (S j)) mod 4 = 0.
Proof.
  rewrite pow4_S, N.Div0.mod_mul_r, He4, N.add_0_l, N.mul_comm. apply N.Div0.mod_mul.
Qed.
Hypothesis Hok : forall t M e, (t <= k0)%nat -> M = (M0 + t)%nat -> InvW t e -> okW (lowW e M).
Lemma phaseW d : forall t q M e, (t + d = k0)%nat -> M = (M0 + t)%nat -> (j + 2 * k0 <= q + t + 1)%nat -> (j + t <= M)%nat ->
  (M + q + 2 <= 2 * n)%nat ->
  e mod 4 = 0 -> 2 * p4 (q + 2) < 15 * e -> e < 2 * p4 (S M) -> InvW t e ->
  ChOK (S M) (hOf M e) (lowW e M ++ [pDp]) (Gq q) (Hq q).
Proof.
  induction d as [|d IH]; intros t q M e Et EMt Eq EM EMq H4 Hlo Hhi HI.
  - assert (Etk : t = k0) by (clear - Et; lia). subst t.
    assert (A1 : q = (k0 - 1 + (q - (k0 - 1)))%nat) by (clear - Eq Hkj Hk0; lia).
    assert (A2 : (S k0 <= M)%nat) by (clear - EM Hkj Hk0; lia).
    assert (A3 : 4 * N.of_nat (M + (q - (k0 - 1))) + 7 <= p4 k0) by (clear - EMq Eq Hsz Hk0; lia).
    assert (A4 : (q - (k0 - 1))%nat = O -> (e / p4 (S k0)) mod 4 = 2) by (intro Z0; exfalso; clear - Z0 Eq Hkj Hk0; lia).
    apply (phaseD (q - (k0 - 1)) q M e A1 H4 Hlo Hhi); [| exact A4 | exact A2 | exact A3].
    unfold InvW in HI. pose proof (N.div_mod e (p4 (S (j + k0))) ltac:(pose proof (p4_pos (S (j + k0))); (clear - H; lia))) as ED.
    rewrite HI in ED. rewrite ED.
    apply N.divide_add_r; [apply N.divide_mul_l, p4_div; clear; lia|].
    pose proof (N.div_mod (e1 mod p4 (S j)) 4 ltac:((clear; lia))) as E4. rewrite a4, N.add_0_r in E4. rewrite E4.
    exists (e1 mod p4 (S j) / 4). rewrite (pow4_S k0). ring.
  - destruct q as [|q']; [clear - Eq Et Hkj Hk0; lia|].
    replace (S q' + 2)%nat with (S (S (S q'))) in Hlo by (clear; lia). rewrite (pow4_S (S (S q'))) in Hlo.
    assert (H4' : (4 * e - 2 * p4 (S (S q'))) mod 4 = 0).
    { rewrite (pow4_S (S q')) in Hlo |- *. replace (2 * (4 * p4 (S q'))) with (4 * (2 * p4 (S q'))) by (clear; lia). apply sub_mod4. clear - Hlo. lia. }
    assert (Hge : 2 * p4 (S (S q')) <= 4 * e) by (clear - Hlo; lia).
    assert (Hjq : (S (j + S t) <= S (S q'))%nat) by (clear - Eq Et Hkj Hk0; lia).
    assert (HI' : InvW (S t) (4 * e - 2 * p4 (S (S q')))).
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
    assert (B2 : S M = (M0 + S t)%nat) by (clear - EMt; lia). assert (B3 : (S t <= k0)%nat) by (clear - Et; lia).
    apply num_step; [exact H4 | exact Hhi | exact Hge | exact (Hok (S t) (S M) _ B3 B2 HI') |].
    assert (C1 : (S t + d = k0)%nat) by (clear - Et; lia).
    assert (C2 : (j + 2 * k0 <= q' + S t + 1)%nat) by (clear - Eq; lia).
    assert (C3 : (S M + q' + 2 <= 2 * n)%nat) by (clear - EMq; lia).
    apply (IH (S t) q' (S M) _ C1 B2 C2 B1 C3 H4'); [| |exact HI'].
    + replace (q' + 2)%nat with (S (S q')) by (clear; lia). clear - Hlo. lia.
    + rewrite (pow4_S (S M)). clear - Hhi. lia.
Qed.
Theorem climbG q : (j + 2 * k0 <= q + 1)%nat -> (j <= M0)%nat -> (M0 + q + 2 <= 2 * n)%nat -> 2 * p4 (q + 2) < 15 * e1 -> e1 < 2 * p4 (S M0) ->
  okW (lowW e1 M0) /\ ChOK (S M0) (hOf M0 e1) (lowW e1 M0 ++ [pDp]) (Gq q) (Hq q).
Proof.
  intros Q J B Hlo Hhi.
  assert (I0 : InvW 0 e1) by (unfold InvW; rewrite Nat.add_0_r, N.mul_1_l; reflexivity).
  split; [apply (Hok 0 M0 e1); [lia|lia|exact I0]|].
  apply (phaseW k0 0 q M0 e1); try assumption; (clear - J Q;lia).
Qed.
End ClimbG.
Section Climb.
Variables (n k0 j : nat) (e1 : N).
Hypothesis Hk0 : (1 <= k0)%nat.
Hypothesis Hkj : (k0 <= j)%nat.
Hypothesis Hn : (2 * k0 + j + 2 <= n)%nat.
Hypothesis Hsz : 8 * N.of_nat n + 7 <= p4 k0.
Hypothesis He4 : e1 mod 4 = 0.
Hypothesis Hdj : (e1 / p4 j) mod 4 <> 3.
Hypothesis Hwj : okW (lowW e1 j).
Lemma p4_mono a b : (a <= b)%nat -> p4 a <= p4 b.
Proof. intro H. apply N.pow_le_mono_r; lia. Qed.
Lemma okW_W t M e : InvW j e1 t e -> (j + t <= M)%nat -> (M <= 2 * n)%nat -> okW (lowW e M).
Proof.
  intros HI HM HMn. unfold InvW in HI.
  assert (Ej : (1 <= j + t)%nat) by (clear - Hk0 Hkj; lia).
  apply (okW_low e M (j + t) Ej HM).
  - rewrite <- (digit_mod e (j + t) (S (j + t))) by lia. rewrite HI.
    rewrite p4_add, (N.mul_comm (p4 j)).
    rewrite N.Div0.div_mul_cancel_l by (pose proof (p4_pos t); lia).
    rewrite (digit_mod e1 j (S j)) by lia. exact Hdj.
  - rewrite lin3r20_jumpc.lowW_mod, HI, (lowW_shift _ j t (a4 j e1 He4)), <- lin3r20_jumpc.lowW_mod.
    apply okW_snocD; [apply NF_lowW | exact Hwj].
  - assert (Hjt : (k0 <= j + t)%nat) by (clear - Hkj; lia).
    pose proof (p4_mono k0 (j + t) Hjt) as Hm. clear - Hm Hsz HMn. lia.
Qed.
Theorem climb_ok : p4 n <= e1 -> e1 < 2 * p4 (S n) ->
  okW (lowW e1 n) /\ ChOK (S n) (hOf n e1) (lowW e1 n ++ [pDp]) (Gq (n - 2)) (Hq (n - 2)).
Proof.
  intros Hlo Hhi. pose proof (p4_pos n). apply (climbG n k0 j e1 n Hk0 Hkj Hsz He4); try (clear - Hn; lia); [|replace (n - 2 + 2)%nat with n by (clear - Hn; lia); lia|exact Hhi].
  intros t M e Ht EM HI. apply (okW_W t M e HI); clear - Ht EM Hn; lia.
Qed.
End Climb.
