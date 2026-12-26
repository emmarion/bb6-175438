From L3 Require lin3e19_can lin3r14_win.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3e23_seq lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_word lin3e36_res lin3e78_old lin3e36_word.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Notation pA := lin3k_phi.pA.
Lemma Tv_rep x k t : 3 * Tv (repeat x k ++ t) + tdg x * p4 (S (length t)) = tdg x * p4 (S (k + length t)) + 3 * Tv t.
Proof.
  induction k as [|k IH]; [cbn [repeat app Nat.add]; lia|].
  cbn [repeat app Tv]. rewrite length_app, repeat_length.
  replace (S k + length t)%nat with (S (k + length t)) by lia. rewrite (pow4_S (S (k + length t))). lia.
Qed.
Definition NA (w : list ps) : Prop := Forall (fun x => x = pB \/ x = pC \/ x = pD) w.
Lemma NA_NF w : NA w -> NF w.
Proof. intro H. eapply Forall_impl; [|exact H]. intros x [->|[->| ->]]; reflexivity. Qed.
Lemma NA_ok w : NA w -> okW w.
Proof.
  induction 1 as [|x v Hx Hv IH]; [exact I|]. cbn [okW]. split; [exact IH|]. destruct Hx as [->|[->| ->]]; exact I.
Qed.
Lemma NA_rep x k : (x = pB \/ x = pC \/ x = pD) -> NA (repeat x k).
Proof. intro H. apply Forall_forall. intros y Hy. apply repeat_spec in Hy. subst. exact H. Qed.
Lemma NA_alt k : NA (alt pC pD [] k).
Proof. induction k as [|k IH]; [constructor|]. cbn [alt]. constructor; [tauto|]. constructor; [tauto | exact IH]. Qed.
Lemma NF_rep x k : nfz x = true -> NF (repeat x k).
Proof. intro H. apply Forall_forall. intros y Hy. apply repeat_spec in Hy. subst. exact H. Qed.
Lemma altCD_Tv k : 15 * Tv (alt pC pD [] k) + 16 = 16 * p4 (2 * k).
Proof.
  pose proof (alt_Tv pC pD [] k) as H. cbn [tdg length Tv] in H. rewrite Nat.add_0_r in H. rewrite !pow4_S in H.
  change (4 ^ N.of_nat 0) with 1 in H. lia.
Qed.
Lemma p16_lin k : (1 <= k)%nat -> 240 * N.of_nat k + 405 <= 44 * p4 (2 * k).
Proof.
  induction 1 as [|k Hk IH]; [cbn; lia|]. replace (2 * S k)%nat with (S (S (2 * k))) by lia. rewrite !pow4_S. lia.
Qed.
Lemma okW_tailalt u k : NF u -> (length u <= 2 * k + 5)%nat -> (1 <= k)%nat -> okW (u ++ alt pC pD [] k).
Proof.
  intros Hu Hl Hk.
  assert (HN : NF (u ++ alt pC pD [] k)) by (apply NF_app; split; [exact Hu | apply NA_NF, NA_alt]).
  apply okW_ext; [exact HN | apply NA_ok, NA_alt|].
  pose proof (lin3r14_win.sD_NF_bnd _ HN) as B. rewrite length_app, alt_len in B. cbn [length] in B.
  rewrite alt_len. cbn [length]. rewrite Nat.add_0_r, pow4_S.
  pose proof (altCD_Tv k) as T. pose proof (p16_lin k Hk) as G. lia.
Qed.
Lemma sO_15 ka i : (1 <= ka)%nat -> 15 * sO ka i + 160 * uK ka = 1044 * 16 ^ N.of_nat i + 360 * (uK ka * 16 ^ N.of_nat i) + 16.
Proof.
  intro Hk. unfold sO, cK, uK. rewrite <- (lK_4 ka Hk), <- (Ai_5 i). ring.
Qed.
Lemma OldP_word ka i w : (3 <= ka)%nat -> NF w -> okW w -> Tv w + sO ka i = p4 (S (length w)) -> 1 <= Tv w ->
  (length w <= 2 * ka + 5)%nat -> OldP ka i (length w).
Proof.
  intros Hk Hn Hok ET HT Hl.
  assert (Et : lowW (p4 (S (length w)) - sO ka i) (length w) = w).
  { replace (p4 (S (length w)) - sO ka i) with (Tv ([] ++ w)) by (cbn [app]; lia). apply lowW_eq; [exact Hn | reflexivity]. }
  pose proof (wKN_eq ka) as EW. unfold wKN in EW.
  assert (ElK : lK ka = 4 * LpN (ka - 2) + 1) by (unfold lK; replace (ka - 1)%nat with (S (ka - 2)) by lia; apply LpN_S).
  pose proof (LpN_lin (ka - 2)) as LL.
  assert (Hs : 40 * lK ka + 84 <= sO ka i) by (unfold sO; lia).
  pose proof (lin3r14_win.sD_NF_bnd _ Hn) as B.
  unfold OldP. rewrite Et. split; [lia|]. split; [lia|]. split; [exact Hok|]. lia.
Qed.
Ltac p4x Y := match goal with |- 4 ^ N.of_nat ?X = _ => replace X with Y by lia end; rewrite ?p4_add; reflexivity.
Lemma uK_p4 ka : uK ka = p4 ka. Proof. reflexivity. Qed.
Definition wA0 (m : nat) : list ps := pD :: repeat pB m ++ [pC; pB; pC].
Lemma fam_A0 m : OldP (3 + m) 0 (length (wA0 m)).
Proof.
  assert (HNA : NA (wA0 m)).
  { unfold wA0. constructor; [tauto|]. apply Forall_app. split; [apply NA_rep; tauto | repeat constructor; tauto]. }
  assert (HL : length (wA0 m) = (m + 4)%nat) by (unfold wA0; cbn [length]; rewrite length_app, repeat_length; cbn [length]; lia).
  pose proof (Tv_rep pB m [pC; pB; pC]) as T3. cbn [tdg length Tv] in T3.
  pose proof (sO_15 (3 + m) 0 ltac:(lia)) as S15. rewrite uK_p4 in S15. change (16 ^ N.of_nat 0) with 1 in S15.
  assert (E1 : p4 (3 + m) = 64 * p4 m) by (p4x (3 + m)%nat).
  assert (E2 : p4 (S (m + 3)) = 256 * p4 m) by (p4x (4 + m)%nat).
  assert (E3 : p4 (S (m + 4)) = 1024 * p4 m) by (p4x (5 + m)%nat).
  change (p4 4) with 256 in T3. change (p4 3) with 64 in T3. change (p4 2) with 16 in T3. change (p4 1) with 4 in T3.
  pose proof (lin3e19_can.p4_pos m) as Pm.
  assert (ET : Tv (wA0 m) = Tv (repeat pB m ++ [pC; pB; pC])) by (unfold wA0; cbn [Tv tdg]; lia).
  apply OldP_word; [lia | apply NA_NF; exact HNA | apply NA_ok; exact HNA | rewrite HL, ET; lia | rewrite ET; lia | rewrite HL; lia].
Qed.
Definition wA (i m : nat) : list ps := [pB; pB] ++ repeat pD (2 * i - 1) ++ repeat pB m ++ [pC; pB; pC] ++ alt pC pD [] i.
Lemma fam_A i m : (1 <= i)%nat -> OldP (2 * i + 2 + m) i (length (wA i m)).
Proof.
  intro Hi.
  set (t1 := alt pC pD [] i). set (t2 := [pC; pB; pC] ++ t1). set (t3 := repeat pB m ++ t2). set (t4 := repeat pD (2 * i - 1) ++ t3).
  assert (L1 : length t1 = (2 * i)%nat) by (unfold t1; rewrite alt_len; cbn [length]; lia).
  assert (L2 : length t2 = (2 * i + 3)%nat) by (unfold t2; cbn [app length]; lia).
  assert (L3 : length t3 = (m + (2 * i + 3))%nat) by (unfold t3; rewrite length_app, repeat_length; lia).
  assert (L4 : length t4 = (2 * i - 1 + (m + (2 * i + 3)))%nat) by (unfold t4; rewrite length_app, repeat_length; lia).
  assert (HNA : NA (wA i m)).
  { unfold wA. repeat (apply Forall_app; split); try (apply NA_rep; tauto); try apply NA_alt; repeat constructor; tauto. }
  assert (HL : length (wA i m) = (4 * i + m + 4)%nat) by (change (wA i m) with (pB :: pB :: t4); cbn [length]; lia).
  set (e := p4 (2 * i)). set (pm := p4 m). set (F := e * pm). set (H := e * F).
  pose proof (altCD_Tv i) as T1. fold t1 e in T1.
  assert (T2 : Tv t2 = 100 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1.
    assert (X1 : p4 (S (S (S (2 * i)))) = 64 * e) by (p4x (3 + 2 * i)%nat).
    assert (X2 : p4 (S (S (2 * i))) = 16 * e) by (p4x (2 + 2 * i)%nat).
    assert (X3 : p4 (S (2 * i)) = 4 * e) by (p4x (1 + 2 * i)%nat). lia. }
  pose proof (Tv_rep pB m t2) as T3. fold t3 in T3. cbn [tdg] in T3. rewrite L2 in T3.
  assert (X4 : p4 (S (2 * i + 3)) = 256 * e) by (p4x (4 + 2 * i)%nat).
  assert (X5 : p4 (S (m + (2 * i + 3))) = 256 * F) by (p4x (4 + (2 * i + m))%nat).
  pose proof (Tv_rep pD (2 * i - 1) t3) as T4. fold t4 in T4. cbn [tdg] in T4.
  assert (TW : Tv (wA i m) = 640 * H + Tv t4).
  { change (wA i m) with (pB :: pB :: t4). cbn [Tv tdg length]. rewrite L4.
    assert (X6 : p4 (S (S (2 * i - 1 + (m + (2 * i + 3))))) = 256 * H) by (p4x (4 + (2 * i + (2 * i + m)))%nat).
    assert (X7 : p4 (S (2 * i - 1 + (m + (2 * i + 3)))) = 64 * H) by (p4x (3 + (2 * i + (2 * i + m)))%nat). lia. }
  assert (X8 : p4 (S (4 * i + m + 4)) = 1024 * H) by (p4x (5 + (2 * i + (2 * i + m)))%nat).
  pose proof (sO_15 (2 * i + 2 + m) i ltac:(lia)) as S15. rewrite uK_p4, pow16_4 in S15. fold e in S15.
  assert (X9 : p4 (2 * i + 2 + m) = 16 * F) by (p4x (2 + (2 * i + m))%nat).
  rewrite X9 in S15. replace (16 * F * e) with (16 * H) in S15 by (unfold H; ring).
  assert (Pe : 1 <= e) by apply lin3e19_can.p4_pos. assert (Ppm : 1 <= pm) by apply lin3e19_can.p4_pos. assert (PF : 1 <= F) by (unfold F; change 1 with (1 * 1); apply N.mul_le_mono; assumption).
  assert (PH : 1 <= H) by (unfold H; change 1 with (1 * 1); apply N.mul_le_mono; assumption).
  apply OldP_word; [lia | apply NA_NF; exact HNA | apply NA_ok; exact HNA | rewrite HL, TW; lia | rewrite TW; lia | rewrite HL; lia].
Qed.
Ltac posH e H := assert (Pe : 1 <= e) by apply lin3e19_can.p4_pos; assert (PH : 1 <= H) by (unfold H; change 1 with (1 * 1); apply N.mul_le_mono; assumption).
Definition wBe1 (i : nat) : list ps := [pB; pC] ++ repeat pA (2 * i - 2) ++ [pD; pC] ++ alt pC pD [] i.
Lemma fam_Be1 i : (2 <= i)%nat -> OldP (2 * i) i (length (wBe1 i)).
Proof.
  intro Hi.
  set (t1 := alt pC pD [] i). set (t2 := [pD; pC] ++ t1). set (t3 := repeat pA (2 * i - 2) ++ t2).
  assert (L1 : length t1 = (2 * i)%nat) by (unfold t1; rewrite alt_len; cbn [length]; lia).
  assert (L2 : length t2 = (2 * i + 2)%nat) by (unfold t2; cbn [app length]; lia).
  assert (L3 : length t3 = (2 * i - 2 + (2 * i + 2))%nat) by (unfold t3; rewrite length_app, repeat_length; lia).
  assert (HL : length (wBe1 i) = (4 * i + 2)%nat) by (change (wBe1 i) with (pB :: pC :: t3); cbn [length]; lia).
  assert (HN : NF ([pB; pC] ++ repeat pA (2 * i - 2) ++ [pD; pC])).
  { repeat (apply NF_app; split); try (apply NF_rep; reflexivity); repeat constructor. }
  assert (HOK : okW (wBe1 i)).
  { replace (wBe1 i) with (([pB; pC] ++ repeat pA (2 * i - 2) ++ [pD; pC]) ++ alt pC pD [] i) by (unfold wBe1; rewrite <- !app_assoc; reflexivity).
    apply okW_tailalt; [exact HN | rewrite !length_app, repeat_length; cbn [length]; lia | lia]. }
  assert (HNF : NF (wBe1 i)).
  { replace (wBe1 i) with (([pB; pC] ++ repeat pA (2 * i - 2) ++ [pD; pC]) ++ alt pC pD [] i) by (unfold wBe1; rewrite <- !app_assoc; reflexivity).
    apply NF_app. split; [exact HN | apply NA_NF, NA_alt]. }
  set (e := p4 (2 * i)). set (H := e * e).
  pose proof (altCD_Tv i) as T1. fold t1 e in T1.
  assert (T2 : Tv t2 = 4 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1. assert (X3 : p4 (S (2 * i)) = 4 * e) by (p4x (1 + 2 * i)%nat). lia. }
  pose proof (Tv_rep pA (2 * i - 2) t2) as T3. fold t3 in T3. cbn [tdg] in T3. rewrite L2 in T3.
  assert (X4 : p4 (S (2 * i + 2)) = 64 * e) by (p4x (3 + 2 * i)%nat).
  assert (X5 : p4 (S (2 * i - 2 + (2 * i + 2))) = 4 * H) by (p4x (1 + (2 * i + 2 * i))%nat).
  assert (TW : Tv (wBe1 i) = 36 * H + Tv t3).
  { change (wBe1 i) with (pB :: pC :: t3). cbn [Tv tdg length]. rewrite L3.
    assert (X6 : p4 (S (S (2 * i - 2 + (2 * i + 2)))) = 16 * H) by (p4x (2 + (2 * i + 2 * i))%nat). lia. }
  assert (X8 : p4 (S (4 * i + 2)) = 64 * H) by (p4x (3 + (2 * i + 2 * i))%nat).
  pose proof (sO_15 (2 * i) i ltac:(lia)) as S15. rewrite uK_p4, pow16_4 in S15. fold e in S15. fold H in S15.
  posH e H.
  apply OldP_word; [lia | exact HNF | exact HOK | rewrite HL, TW; lia | rewrite TW; lia | rewrite HL; lia].
Qed.
Definition wBe2 (j : nat) : list ps := [pB; pC] ++ repeat pA (2 * j - 3) ++ [pB; pA; pB; pA; pD] ++ alt pC pD [] j.
Lemma fam_Be2 j : (2 <= j)%nat -> OldP (2 * j) (S j) (length (wBe2 j)).
Proof.
  intro Hi.
  set (t1 := alt pC pD [] j). set (t2 := [pB; pA; pB; pA; pD] ++ t1). set (t3 := repeat pA (2 * j - 3) ++ t2).
  assert (L1 : length t1 = (2 * j)%nat) by (unfold t1; rewrite alt_len; cbn [length]; lia).
  assert (L2 : length t2 = (2 * j + 5)%nat) by (unfold t2; cbn [app length]; lia).
  assert (L3 : length t3 = (2 * j - 3 + (2 * j + 5))%nat) by (unfold t3; rewrite length_app, repeat_length; lia).
  assert (HL : length (wBe2 j) = (4 * j + 4)%nat) by (change (wBe2 j) with (pB :: pC :: t3); cbn [length]; lia).
  assert (HN : NF ([pB; pC] ++ repeat pA (2 * j - 3) ++ [pB; pA; pB; pA; pD])).
  { repeat (apply NF_app; split); try (apply NF_rep; reflexivity); repeat constructor. }
  assert (HOK : okW (wBe2 j)).
  { replace (wBe2 j) with (([pB; pC] ++ repeat pA (2 * j - 3) ++ [pB; pA; pB; pA; pD]) ++ alt pC pD [] j) by (unfold wBe2; rewrite <- !app_assoc; reflexivity).
    apply okW_tailalt; [exact HN | rewrite !length_app, repeat_length; cbn [length]; lia | lia]. }
  assert (HNF : NF (wBe2 j)).
  { replace (wBe2 j) with (([pB; pC] ++ repeat pA (2 * j - 3) ++ [pB; pA; pB; pA; pD]) ++ alt pC pD [] j) by (unfold wBe2; rewrite <- !app_assoc; reflexivity).
    apply NF_app. split; [exact HN | apply NA_NF, NA_alt]. }
  set (e := p4 (2 * j)). set (H := e * e).
  pose proof (altCD_Tv j) as T1. fold t1 e in T1.
  assert (T2 : Tv t2 = 2992 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1.
    assert (X0 : p4 (S (S (S (S (S (2 * j)))))) = 1024 * e) by (p4x (5 + 2 * j)%nat).
    assert (X1 : p4 (S (S (S (S (2 * j))))) = 256 * e) by (p4x (4 + 2 * j)%nat).
    assert (X2 : p4 (S (S (S (2 * j)))) = 64 * e) by (p4x (3 + 2 * j)%nat).
    assert (X3 : p4 (S (S (2 * j))) = 16 * e) by (p4x (2 + 2 * j)%nat). lia. }
  pose proof (Tv_rep pA (2 * j - 3) t2) as T3. fold t3 in T3. cbn [tdg] in T3. rewrite L2 in T3.
  assert (X4 : p4 (S (2 * j + 5)) = 4096 * e) by (p4x (6 + 2 * j)%nat).
  assert (X5 : p4 (S (2 * j - 3 + (2 * j + 5))) = 64 * H) by (p4x (3 + (2 * j + 2 * j))%nat).
  assert (TW : Tv (wBe2 j) = 576 * H + Tv t3).
  { change (wBe2 j) with (pB :: pC :: t3). cbn [Tv tdg length]. rewrite L3.
    assert (X6 : p4 (S (S (2 * j - 3 + (2 * j + 5)))) = 256 * H) by (p4x (4 + (2 * j + 2 * j))%nat). lia. }
  assert (X8 : p4 (S (4 * j + 4)) = 1024 * H) by (p4x (5 + (2 * j + 2 * j))%nat).
  pose proof (sO_15 (2 * j) (S j) ltac:(lia)) as S15. rewrite uK_p4, pow16_4 in S15.
  assert (X9 : p4 (2 * S j) = 16 * e) by (p4x (2 + 2 * j)%nat). rewrite X9 in S15. fold e in S15.
  replace (e * (16 * e)) with (16 * H) in S15 by (unfold H; ring).
  posH e H.
  apply OldP_word; [lia | exact HNF | exact HOK | rewrite HL, TW; lia | rewrite TW; lia | rewrite HL; lia].
Qed.
Definition wBo1 (i : nat) : list ps := [pB; pC] ++ repeat pA (2 * i - 1) ++ [pB; pC] ++ alt pC pD [] i.
Lemma fam_Bo1 i : (1 <= i)%nat -> OldP (2 * i + 1) i (length (wBo1 i)).
Proof.
  intro Hi.
  set (t1 := alt pC pD [] i). set (t2 := [pB; pC] ++ t1). set (t3 := repeat pA (2 * i - 1) ++ t2).
  assert (L1 : length t1 = (2 * i)%nat) by (unfold t1; rewrite alt_len; cbn [length]; lia).
  assert (L2 : length t2 = (2 * i + 2)%nat) by (unfold t2; cbn [app length]; lia).
  assert (L3 : length t3 = (2 * i - 1 + (2 * i + 2))%nat) by (unfold t3; rewrite length_app, repeat_length; lia).
  assert (HL : length (wBo1 i) = (4 * i + 3)%nat) by (change (wBo1 i) with (pB :: pC :: t3); cbn [length]; lia).
  assert (HN : NF ([pB; pC] ++ repeat pA (2 * i - 1) ++ [pB; pC])).
  { repeat (apply NF_app; split); try (apply NF_rep; reflexivity); repeat constructor. }
  assert (HOK : okW (wBo1 i)).
  { replace (wBo1 i) with (([pB; pC] ++ repeat pA (2 * i - 1) ++ [pB; pC]) ++ alt pC pD [] i) by (unfold wBo1; rewrite <- !app_assoc; reflexivity).
    apply okW_tailalt; [exact HN | rewrite !length_app, repeat_length; cbn [length]; lia | lia]. }
  assert (HNF : NF (wBo1 i)).
  { replace (wBo1 i) with (([pB; pC] ++ repeat pA (2 * i - 1) ++ [pB; pC]) ++ alt pC pD [] i) by (unfold wBo1; rewrite <- !app_assoc; reflexivity).
    apply NF_app. split; [exact HN | apply NA_NF, NA_alt]. }
  set (e := p4 (2 * i)). set (H := e * e).
  pose proof (altCD_Tv i) as T1. fold t1 e in T1.
  assert (T2 : Tv t2 = 36 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1.
    assert (X2 : p4 (S (S (2 * i))) = 16 * e) by (p4x (2 + 2 * i)%nat).
    assert (X3 : p4 (S (2 * i)) = 4 * e) by (p4x (1 + 2 * i)%nat). lia. }
  pose proof (Tv_rep pA (2 * i - 1) t2) as T3. fold t3 in T3. cbn [tdg] in T3. rewrite L2 in T3.
  assert (X4 : p4 (S (2 * i + 2)) = 64 * e) by (p4x (3 + 2 * i)%nat).
  assert (X5 : p4 (S (2 * i - 1 + (2 * i + 2))) = 16 * H) by (p4x (2 + (2 * i + 2 * i))%nat).
  assert (TW : Tv (wBo1 i) = 144 * H + Tv t3).
  { change (wBo1 i) with (pB :: pC :: t3). cbn [Tv tdg length]. rewrite L3.
    assert (X6 : p4 (S (S (2 * i - 1 + (2 * i + 2)))) = 64 * H) by (p4x (3 + (2 * i + 2 * i))%nat). lia. }
  assert (X8 : p4 (S (4 * i + 3)) = 256 * H) by (p4x (4 + (2 * i + 2 * i))%nat).
  pose proof (sO_15 (2 * i + 1) i ltac:(lia)) as S15. rewrite uK_p4, pow16_4 in S15.
  assert (X9 : p4 (2 * i + 1) = 4 * e) by (p4x (1 + 2 * i)%nat). rewrite X9 in S15. fold e in S15.
  replace (4 * e * e) with (4 * H) in S15 by (unfold H; ring).
  posH e H.
  apply OldP_word; [lia | exact HNF | exact HOK | rewrite HL, TW; lia | rewrite TW; lia | rewrite HL; lia].
Qed.
Definition wBo2 (j : nat) : list ps := [pB; pC] ++ repeat pA (2 * j - 2) ++ [pB; pA; pA] ++ alt pC pD [] (S j).
Lemma fam_Bo2 j : (1 <= j)%nat -> OldP (2 * j + 1) (S j) (length (wBo2 j)).
Proof.
  intro Hi.
  set (t1 := alt pC pD [] (S j)). set (t2 := [pB; pA; pA] ++ t1). set (t3 := repeat pA (2 * j - 2) ++ t2).
  assert (L1 : length t1 = (2 * j + 2)%nat) by (unfold t1; rewrite alt_len; cbn [length]; lia).
  assert (L2 : length t2 = (2 * j + 5)%nat) by (unfold t2; cbn [app length]; lia).
  assert (L3 : length t3 = (2 * j - 2 + (2 * j + 5))%nat) by (unfold t3; rewrite length_app, repeat_length; lia).
  assert (HL : length (wBo2 j) = (4 * j + 5)%nat) by (change (wBo2 j) with (pB :: pC :: t3); cbn [length]; lia).
  assert (HN : NF ([pB; pC] ++ repeat pA (2 * j - 2) ++ [pB; pA; pA])).
  { repeat (apply NF_app; split); try (apply NF_rep; reflexivity); repeat constructor. }
  assert (HOK : okW (wBo2 j)).
  { replace (wBo2 j) with (([pB; pC] ++ repeat pA (2 * j - 2) ++ [pB; pA; pA]) ++ alt pC pD [] (S j)) by (unfold wBo2; rewrite <- !app_assoc; reflexivity).
    apply okW_tailalt; [exact HN | rewrite !length_app, repeat_length; cbn [length]; lia | lia]. }
  assert (HNF : NF (wBo2 j)).
  { replace (wBo2 j) with (([pB; pC] ++ repeat pA (2 * j - 2) ++ [pB; pA; pA]) ++ alt pC pD [] (S j)) by (unfold wBo2; rewrite <- !app_assoc; reflexivity).
    apply NF_app. split; [exact HN | apply NA_NF, NA_alt]. }
  set (e := p4 (2 * j)). set (H := e * e).
  pose proof (altCD_Tv (S j)) as T1. fold t1 in T1.
  assert (X9 : p4 (2 * S j) = 16 * e) by (p4x (2 + 2 * j)%nat). rewrite X9 in T1.
  assert (T2 : Tv t2 = 3008 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1.
    assert (X0 : p4 (S (S (S (2 * j + 2)))) = 1024 * e) by (p4x (5 + 2 * j)%nat).
    assert (X1 : p4 (S (S (2 * j + 2))) = 256 * e) by (p4x (4 + 2 * j)%nat).
    assert (X2 : p4 (S (2 * j + 2)) = 64 * e) by (p4x (3 + 2 * j)%nat). lia. }
  pose proof (Tv_rep pA (2 * j - 2) t2) as T3. fold t3 in T3. cbn [tdg] in T3. rewrite L2 in T3.
  assert (X4 : p4 (S (2 * j + 5)) = 4096 * e) by (p4x (6 + 2 * j)%nat).
  assert (X5 : p4 (S (2 * j - 2 + (2 * j + 5))) = 256 * H) by (p4x (4 + (2 * j + 2 * j))%nat).
  assert (TW : Tv (wBo2 j) = 2304 * H + Tv t3).
  { change (wBo2 j) with (pB :: pC :: t3). cbn [Tv tdg length]. rewrite L3.
    assert (X6 : p4 (S (S (2 * j - 2 + (2 * j + 5)))) = 1024 * H) by (p4x (5 + (2 * j + 2 * j))%nat). lia. }
  assert (X8 : p4 (S (4 * j + 5)) = 4096 * H) by (p4x (6 + (2 * j + 2 * j))%nat).
  pose proof (sO_15 (2 * j + 1) (S j) ltac:(lia)) as S15. rewrite uK_p4, pow16_4 in S15.
  assert (X7 : p4 (2 * j + 1) = 4 * e) by (p4x (1 + 2 * j)%nat). rewrite X7, X9 in S15.
  replace (4 * e * (16 * e)) with (64 * H) in S15 by (unfold H; ring).
  posH e H.
  apply OldP_word; [lia | exact HNF | exact HOK | rewrite HL, TW; lia | rewrite TW; lia | rewrite HL; lia].
Qed.
Theorem OldOK_all ka : (3 <= ka)%nat -> OldOK ka.
Proof.
  intros Hk i Hi. unfold i0K in Hi. pose proof (Nat.Div0.mul_div_le ka 2) as D1.
  assert (D2 : (ka < 2 * (ka / 2) + 2)%nat).
  { pose proof (Nat.div_mod_eq ka 2) as E. pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia. }
  destruct (Nat.eq_dec i 0) as [->|Hi0].
  { exists (length (wA0 (ka - 3))). replace ka with (3 + (ka - 3))%nat at 1 by lia. apply fam_A0. }
  destruct (le_lt_dec (2 * i + 2) ka) as [HA|HB].
  { exists (length (wA i (ka - 2 * i - 2))). replace ka with (2 * i + 2 + (ka - 2 * i - 2))%nat at 1 by lia. apply fam_A. lia. }
  assert (C : (ka = 2 * i \/ ka = 2 * (i - 1) /\ 1 <= i \/ ka = 2 * i + 1 \/ ka = 2 * (i - 1) + 1 /\ 1 <= i)%nat) by lia.
  destruct C as [C|[[C C1]|[C|[C C1]]]].
  - exists (length (wBe1 i)). rewrite C at 1. apply fam_Be1. lia.
  - exists (length (wBe2 (i - 1))). rewrite C at 1. replace i with (S (i - 1)) at 2 by lia. apply fam_Be2. lia.
  - exists (length (wBo1 i)). rewrite C at 1. apply fam_Bo1. lia.
  - exists (length (wBo2 (i - 1))). rewrite C at 1. replace i with (S (i - 1)) at 2 by lia. apply fam_Bo2. lia.
Qed.
