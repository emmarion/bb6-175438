From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_sweep lin3e107_frzv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e126_frz2 lin3e126_foldz lin3e133_frzb lin3e98_frz0 lin3w58_desc.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
From L3 Require Import lin3w58_cell lin3xs8_lad.
Local Open Scope nat_scope.
(* lin3xs8_ladcell (gen_lad.py from lin3w58_cell.v): the K1 wake over fzB p with too little room, small register at any level w = p - 2 - i.  No level, no route, no register margin. *)
Fixpoint hsL (w i : nat) : list N := match i with O => [] | S j => (6 * lin3e0_fastphi.LpF (w + S j))%N :: hsL w j end.
Definition lbehL (w P1 e g i : nat) : list sym := flat_map (fun h => mk6 ++ [S0]^^(N.to_nat h)) (hsL w i) ++ tbehL w P1 e g.
Lemma lbeh_train w P1 e g i r : lbeh w P1 e g i r = lin3d25_train.trainR (map N.to_nat (hsL w i)) (tbeh w P1 e g r).
Proof.
  induction i as [|i IH]; [reflexivity|]. cbn [hsL map lin3d25_train.trainR]. rewrite <- IH. unfold lbeh. cbn [lbody].
  rewrite lin3e0_fastphi.LpF_eq, LpN_eq. replace (N.to_nat (6 * N.of_nat (Lp (w + S i)))) with (6 * Lp (w + S i)) by lia. reflexivity.
Qed.
Lemma lbeh_L w P1 e g i r : lbeh w P1 e g i r = lbehL w P1 e g i *> r.
Proof.
  rewrite lbeh_train. unfold lbehL. induction (hsL w i) as [|h t IH]; cbn [map lin3d25_train.trainR flat_map app]; [apply tbeh_L|].
  rewrite IH, !Str_app_assoc. reflexivity.
Qed.
Theorem vwakeL_ok s p w i e g1 g s1 : 2 <= w -> w + i + 2 = p -> vwakeT s p = Some s1 -> bandE w e ->
  (N.of_nat g1 + 8 * LpN w = N.of_nat e + bneedG p)%N ->
  forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^g1 *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r))) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> lbeh w (p + 1) e g i r) /\
  n' + clS s1 W' + N.to_nat G' + length (lbehL w (p + 1) e g i) = n + clS s W + N.to_nat G + length (tfarL p g1 (p + 1) g).
Proof.
  intros Hw Hi HV HE Eg W G HR. assert (Hp4 : 4 <= p) by lia. destruct s as [[[k Hd] q] Iv]. unfold vwakeT in HV. destruct k; try discriminate HV.
  destruct (Nat.even (bres Iv)) eqn:CE; [|discriminate].
  assert (BL : bres Iv < 4) by (unfold bres; lia).
  assert (B02 : bres Iv = 0 \/ bres Iv = 2).
  { destruct (bres Iv) as [|[|[|[|b]]]]; [left; reflexivity|discriminate CE|right; reflexivity|discriminate CE|lia]. }
  clear CE BL. pose proof HR as (Hne & LW & HH & HX). cbn [cfgS clS kT isV] in *. unfold frz2F in HV.
  destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  assert (HN : N.to_nat (bneedG p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9).
  { pose proof (fzcl_eq p) as EC. rewrite EF in EC. cbn [rl rtl] in EC.
    pose proof (clO_le (p - 1) (2 * Lp (p - 1) - 2)) as BD. unfold clO in BD. rewrite <- EY in BD. cbn [rl rtl] in BD.
    pose proof (Lp_ge (p - 1)). unfold bneedG. rewrite lin3e0_fastphi.LpF_eq, LpN_eq. cbn [rl rtl]. lia. }
  assert (E1 : S (p - 2) = p - 1) by lia.
  assert (ELp : Lp (p - 1) = 4 * Lp (p - 2) + 1) by (rewrite <- E1; reflexivity).
  rewrite LpN_eq in Eg.
  assert (WT : forall D K3 l n r, sweepE [3] (enc D) = End (stkL (0 :: K3)) ->
     cfgR l n (enc (2 :: D)) (tc t1 *> rs (T1 :: Y) ([S0]^^g1 *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r))) -[tm]->+
     cfgR l (3 + n) (enc (2 :: rev K3)) ([S0]^^(6 * Lp (p - 1) - 3) *> lbeh w (p + 1) e g i r)).
  { intros D K3 l n r HS. assert (E2 : S (w + i) = p - 1) by lia. rewrite <- E2. apply (wake_touchL w (p + 1) e g Hw HE i Y ltac:(lia) ltac:(rewrite E2; exact EY) g1); [|exact HS].
    rewrite E2. pose proof (grow_i w Hw i) as GI. unfold E. replace (w + i) with (p - 2) in * by lia. lia. }
  assert (ER : Z.of_N (6 * LpN (p - 1)) = Z.of_nat (6 * Lp (p - 1))) by (rewrite LpN_eq; lia).
  assert (EZ : forall x, fzB p x = fzV Y x) by (intro x; unfold fzB, fzV; rewrite EF; reflexivity).
  assert (Hp' : 2 <= p - 1) by lia. pose proof (Lp_pos (p - 1)) as HLp.
  set (Far := fun r : side => [S0]^^g1 *> fzB (p + 1) ([S0]^^(Nfz (p + 1) + g) *> r)) in *.
  set (Beh := fun r : side => lbeh w (p + 1) e g i r) in *.
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
  - destruct B02 as [CO|CO].
  + dif HV C. bools. apply Some_inj in HV.
    replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g0_law_nilT (p - 1) Y Hp' Far Beh WT X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    assert (ES : s1 = (KE, [], S q, 4 * Iv + 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z) by (subst s1; repeat f_equal; lia).
    rewrite ES.
    apply (fin_stepC K1 [] Iv W G KE [] (S q) (4 * Iv + 2)%Z (6 * Lp (p - 1) - 3) (4 * (mk2 (2 * q) q + 1) + 12 * q + 12) X
             (fun r => fzB p (Far r)) Beh _ _ (tfar_L p g1 (p + 1) g) (lbeh_L w (p + 1) e g i)).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
  + dif HV C. bools. apply Some_inj in HV.
    replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g2_law_nilT (p - 1) Y Hp' Far Beh WT X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    assert (ES : s1 = (KE, [], S q, 4 * Iv + 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z) by (subst s1; repeat f_equal; lia).
    rewrite ES.
    apply (fin_stepC K1 [] Iv W G KE [] (S q) (4 * Iv + 2)%Z (6 * Lp (p - 1) - 3) (4 * (mk2 (2 * q) q + 1) + 12 * q + 12) X
             (fun r => fzB p (Far r)) Beh _ _ (tfar_L p g1 (p + 1) g) (lbeh_L w (p + 1) e g i)).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
  - destruct B02 as [CO|CO].
  + dif HV C. bools.
    replace (2 * Z.of_nat q + 1)%Z with (Z.of_nat (2 * q + 1)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g0_law_hdT (p - 1) Y Hp' Far Beh WT hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], S q, 4 * Iv + 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z).
    { dif HV C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
      - dif HV C3. bools. apply Some_inj in HV. subst s1. rewrite D1 by lia. repeat f_equal. lia. }
    rewrite ES.
    apply (fin_stepC K1 [hd] Iv W G KE [h'] (S q) (4 * Iv + 2)%Z (6 * Lp (p - 1) - 3) (4 * (mk2 (2 * q + 1) q + 1) + 32 * q + 40) X
             (fun r => fzB p (Far r)) Beh _ _ (tfar_L p g1 (p + 1) g) (lbeh_L w (p + 1) e g i)).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
  + dif HV C. bools.
    replace (2 * Z.of_nat q + 1)%Z with (Z.of_nat (2 * q + 1)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g2_law_hdT (p - 1) Y Hp' Far Beh WT hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], S q, 4 * Iv + 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z).
    { dif HV C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
      - dif HV C3. bools. apply Some_inj in HV. subst s1. rewrite D1 by lia. repeat f_equal. lia. }
    rewrite ES.
    apply (fin_stepC K1 [hd] Iv W G KE [h'] (S q) (4 * Iv + 2)%Z (6 * Lp (p - 1) - 3) (4 * (mk2 (2 * q + 1) q + 1) + 32 * q + 40) X
             (fun r => fzB p (Far r)) Beh _ _ (tfar_L p g1 (p + 1) g) (lbeh_L w (p + 1) e g i)).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
Qed.
