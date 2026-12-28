(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e21_to_e196_balance e22_to_e57_ev
 e35_to_e702_origin e72_climb_to_climb e83_to_e105_model e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e78_word.
Import lin3k_phi lin3b1_jump lin3s7_blk lin3e23_seq lin3e35_kap lin3e72_word lin3e36_res lin3e78_old lin3e36_word.
Local Open Scope Z_scope. Local Open Scope N_scope.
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
    assert (X3 : p4 (S (2 * i)) = 4 * e) by (p4x (1 + 2 * i)%nat). clear - X1 X2 X3 e t1;lia. }
  pose proof (Tv_rep pB m t2) as T3. fold t3 in T3. cbn [tdg] in T3. rewrite L2 in T3.
  assert (X4 : p4 (S (2 * i + 3)) = 256 * e) by (p4x (4 + 2 * i)%nat).
  assert (X5 : p4 (S (m + (2 * i + 3))) = 256 * F) by (p4x (4 + (2 * i + m))%nat).
  pose proof (Tv_rep pD (2 * i - 1) t3) as T4. fold t4 in T4. cbn [tdg] in T4.
  assert (TW : Tv (wA i m) = 640 * H + Tv t4).
  { change (wA i m) with (pB :: pB :: t4). cbn [Tv tdg length]. rewrite L4.
    assert (X6 : p4 (S (S (2 * i - 1 + (m + (2 * i + 3))))) = 256 * H) by (p4x (4 + (2 * i + (2 * i + m)))%nat).
    assert (X7 : p4 (S (2 * i - 1 + (m + (2 * i + 3)))) = 64 * H) by (p4x (3 + (2 * i + (2 * i + m)))%nat). (clear - H X6 X7 t3 t4; lia). }
  assert (X8 : p4 (S (4 * i + m + 4)) = 1024 * H) by (p4x (5 + (2 * i + (2 * i + m)))%nat).
  pose proof (sO_15 (2 * i + 2 + m) i ltac:((clear - HL Hi L3 L4 t3 t4; lia))) as S15. rewrite uK_p4, pow16_4 in S15. fold e in S15.
  assert (X9 : p4 (2 * i + 2 + m) = 16 * F) by (p4x (2 + (2 * i + m))%nat).
  rewrite X9 in S15. replace (16 * F * e) with (16 * H) in S15 by (unfold H; ring).
  apply OldP_word; [(clear - Hi; lia) | apply NA_NF; exact HNA | apply NA_ok; exact HNA | rewrite HL, TW; (clear - F H S15 T1 T2 T3 T4 X4 X5 X8 e pm t1 t2 t3 t4; lia) | rewrite TW; (clear - F H e pm t1 t2 t3 t4; lia) | rewrite HL; (clear; (clear; lia))].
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
    assert (X6 : p4 (S (S (2 * i - 2 + (2 * i + 2)))) = 16 * H) by (p4x (2 + (2 * i + 2 * i))%nat). clear - H T1 T2 T3 X4 X5 X6 e t1 t2 t3;lia. }
  assert (X8 : p4 (S (4 * i + 2)) = 64 * H) by (p4x (3 + (2 * i + 2 * i))%nat).
  pose proof (sO_15 (2 * i) i ltac:(clear - Hi T1 T2 T3 X4 e t1 t2 t3;lia)) as S15. rewrite uK_p4, pow16_4 in S15. fold e in S15. fold H in S15.
  posH e H.
  apply OldP_word; [(clear - Hi t1 t2; lia) | exact HNF | exact HOK | rewrite HL, TW; (clear - H S15 T1 T2 T3 X4 X5 X8 e t1 t2 t3; lia) | rewrite TW; (clear - H e t1 t2 t3; lia) | rewrite HL; (clear; (clear; lia))].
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
    assert (X3 : p4 (S (S (2 * j))) = 16 * e) by (p4x (2 + 2 * j)%nat). clear - X0 X1 X2 X3 e t1;lia. }
  pose proof (Tv_rep pA (2 * j - 3) t2) as T3. fold t3 in T3. cbn [tdg] in T3. rewrite L2 in T3.
  assert (X4 : p4 (S (2 * j + 5)) = 4096 * e) by (p4x (6 + 2 * j)%nat).
  assert (X5 : p4 (S (2 * j - 3 + (2 * j + 5))) = 64 * H) by (p4x (3 + (2 * j + 2 * j))%nat).
  assert (TW : Tv (wBe2 j) = 576 * H + Tv t3).
  { change (wBe2 j) with (pB :: pC :: t3). cbn [Tv tdg length]. rewrite L3.
    assert (X6 : p4 (S (S (2 * j - 3 + (2 * j + 5)))) = 256 * H) by (p4x (4 + (2 * j + 2 * j))%nat). clear - H T1 T2 T3 X4 X5 X6 e t1 t2 t3;lia. }
  assert (X8 : p4 (S (4 * j + 4)) = 1024 * H) by (p4x (5 + (2 * j + 2 * j))%nat).
  pose proof (sO_15 (2 * j) (S j) ltac:(clear - Hi T1 T2 T3 X4 e t1 t2 t3;lia)) as S15. rewrite uK_p4, pow16_4 in S15.
  assert (X9 : p4 (2 * S j) = 16 * e) by (p4x (2 + 2 * j)%nat). rewrite X9 in S15. fold e in S15.
  replace (e * (16 * e)) with (16 * H) in S15 by (unfold H; ring).
  posH e H.
  apply OldP_word; [(clear - Hi t1 t2; lia) | exact HNF | exact HOK | rewrite HL, TW; (clear - H S15 T1 T2 T3 X4 X5 X8 e t1 t2 t3; lia) | rewrite TW; (clear - H e t1 t2 t3; lia) | rewrite HL; (clear; (clear; lia))].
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
    assert (X6 : p4 (S (S (2 * i - 1 + (2 * i + 2)))) = 64 * H) by (p4x (3 + (2 * i + 2 * i))%nat). clear - H T1 T2 T3 X4 X5 X6 e t1 t2 t3;lia. }
  assert (X8 : p4 (S (4 * i + 3)) = 256 * H) by (p4x (4 + (2 * i + 2 * i))%nat).
  pose proof (sO_15 (2 * i + 1) i ltac:(clear - Hi T1 T2 T3 X4 e t1 t2 t3;lia)) as S15. rewrite uK_p4, pow16_4 in S15.
  assert (X9 : p4 (2 * i + 1) = 4 * e) by (p4x (1 + 2 * i)%nat). rewrite X9 in S15. fold e in S15.
  replace (4 * e * e) with (4 * H) in S15 by (unfold H; ring).
  posH e H.
  apply OldP_word; [(clear - Hi t1 t2; lia) | exact HNF | exact HOK | rewrite HL, TW; (clear - H S15 T1 T2 T3 X4 X5 X8 e t1 t2 t3; lia) | rewrite TW; (clear - H e t1 t2 t3; lia) | rewrite HL; (clear; (clear; lia))].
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
    assert (X2 : p4 (S (2 * j + 2)) = 64 * e) by (p4x (3 + 2 * j)%nat). clear - X0 X1 X2 e t1;lia. }
  pose proof (Tv_rep pA (2 * j - 2) t2) as T3. fold t3 in T3. cbn [tdg] in T3. rewrite L2 in T3.
  assert (X4 : p4 (S (2 * j + 5)) = 4096 * e) by (p4x (6 + 2 * j)%nat).
  assert (X5 : p4 (S (2 * j - 2 + (2 * j + 5))) = 256 * H) by (p4x (4 + (2 * j + 2 * j))%nat).
  assert (TW : Tv (wBo2 j) = 2304 * H + Tv t3).
  { change (wBo2 j) with (pB :: pC :: t3). cbn [Tv tdg length]. rewrite L3.
    assert (X6 : p4 (S (S (2 * j - 2 + (2 * j + 5)))) = 1024 * H) by (p4x (5 + (2 * j + 2 * j))%nat). (clear - H T1 T2 T3 X4 X5 X6 e t1 t2 t3; lia). }
  assert (X8 : p4 (S (4 * j + 5)) = 4096 * H) by (p4x (6 + (2 * j + 2 * j))%nat).
  pose proof (sO_15 (2 * j + 1) (S j) ltac:(clear - Hi T1 T2 T3 X4 e t1 t2 t3;lia)) as S15. rewrite uK_p4, pow16_4 in S15.
  assert (X7 : p4 (2 * j + 1) = 4 * e) by (p4x (1 + 2 * j)%nat). rewrite X7, X9 in S15.
  replace (4 * e * (16 * e)) with (64 * H) in S15 by (unfold H; ring).
  posH e H.
  apply OldP_word; [(clear - Hi t1 t2; lia) | exact HNF | exact HOK | rewrite HL, TW; (clear - H S15 T1 T2 T3 X4 X5 X8 e t1 t2 t3; lia) | rewrite TW; (clear - H e t1 t2 t3; lia) | rewrite HL; (clear; (clear; lia))].
Qed.
Theorem OldOK_all ka : (3 <= ka)%nat -> OldOK ka.
Proof.
  intros Hk i Hi. unfold i0K in Hi. pose proof (Nat.Div0.mul_div_le ka 2) as D1.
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
End lin3e78_word.

Module lin3e79_can.
Import lin3k_phi lin3b1_jump lin3e21_chk lin3s7_blk lin3e23_seq lin3e35_kap lin3e72_word lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e21_pass
 lin3e78_old lin3e36_word lin3e78_word.
Local Open Scope Z_scope. Local Open Scope N_scope.
Lemma LpN_p4 n : 3 * LpN n + 1 = p4 (S n).
Proof. induction n as [|n IH]; [reflexivity|]. rewrite LpN_S, (pow4_S (S n)). lia. Qed.
Lemma okW_pA v : okW v -> Tv v + sD v + 7 <= p4 (S (length v)) -> okW (pA :: v).
Proof. intros H B. cbn [okW]. split; [exact H|]. pose proof (T_rel v). pose proof (LpN_p4 (length v)). lia. Qed.
Lemma Tv_lt v : Tv v + 4 <= p4 (S (length v)).
Proof.
  induction v as [|x v IH]; [cbn; lia|]. cbn [Tv length]. fold (p4 (S (length v))). rewrite (pow4_S (S (length v))).
  assert (tdg x <= 3) by (destruct x; cbn; lia). nia.
Qed.
Lemma okW_runA a t : NF t -> okW t -> Tv t + 4 * N.of_nat (a + length t) + 7 <= p4 (S (length t)) -> okW (repeat pA a ++ t).
Proof.
  intros Hn Hok. induction a as [|a IH]; intro B; [exact Hok|].
  cbn [repeat app]. apply okW_pA; [apply IH; lia|].
  pose proof (Tv_repA a t) as T. pose proof (sD_repA a t) as S. pose proof (lin3r14_win.sD_NF_bnd t Hn) as Bd.
  rewrite length_app, repeat_length. lia.
Qed.
Lemma p4S_lin l : (1 <= l)%nat -> 4 * N.of_nat l + 7 <= p4 (S l).
Proof. induction 1 as [|l Hl IH]; [cbn; lia|]. rewrite (pow4_S (S l)). lia. Qed.
Definition BCD (x : ps) : Prop := x = pB \/ x = pC \/ x = pD.
Lemma okW_x x v : BCD x -> okW v -> okW (x :: v).
Proof. intros [->|[->| ->]] H; cbn [okW]; split; try exact H; exact I. Qed.
Lemma okW_Ax x v : BCD x -> NF v -> okW v -> (1 <= length v)%nat -> okW (pA :: x :: v).
Proof.
  intros Hx Hn Hok Hl. apply okW_pA; [apply okW_x; assumption|].
  pose proof (Tv_lt v) as T. pose proof (lin3r14_win.sD_NF_bnd v Hn) as Bd. pose proof (p4S_lin (length v) Hl) as PL.
  cbn [Tv sD length]. fold (p4 (S (length v))). rewrite (pow4_S (S (length v))).
  destruct Hx as [->|[->| ->]]; cbn [tdg dlt]; lia.
Qed.
Lemma NF_alt x y t k : nfz x = true -> nfz y = true -> NF t -> NF (alt x y t k).
Proof. intros Hx Hy Ht. induction k as [|k IH]; [exact Ht|]. cbn [alt]. constructor; [exact Hx|]. constructor; [exact Hy | exact IH]. Qed.
Definition Tk (k : nat) : list ps := alt pA pC [pB] k.
Lemma Tk_len k : length (Tk k) = (2 * k + 1)%nat.
Proof. unfold Tk. rewrite alt_len. cbn [length]. lia. Qed.
Lemma Tk_NF k : NF (Tk k).
Proof. apply NF_alt; try reflexivity. repeat constructor. Qed.
Lemma Tk_ok k : okW (Tk k).
Proof.
  induction k as [|k IH]; [cbn; tauto|]. change (Tk (S k)) with (pA :: pC :: Tk k).
  apply okW_Ax; [right; left; reflexivity | apply Tk_NF | exact IH | rewrite Tk_len; lia].
Qed.
Lemma Tk_Tv k : 15 * Tv (Tk k) + 88 = 13 * p4 (2 * k + 2).
Proof.
  pose proof (alt_Tv pA pC [pB] k) as H. cbn [tdg length Tv] in H. fold (Tk k) in H.
  replace (S (2 * k + 1)) with (2 * k + 2)%nat in H by lia. change (4 ^ N.of_nat 1) with 4 in H. change (p4 2) with 16 in H. lia.
Qed.
Lemma okW_NApre u t : NA u -> okW t -> okW (u ++ t).
Proof. induction 1 as [|x v Hx Hv IH]; intro Ht; [exact Ht|]. cbn [app]. apply okW_x; [exact Hx | apply IH; exact Ht]. Qed.
Lemma Tv_repD k w : Tv (repeat pD k ++ w) = Tv w.
Proof. pose proof (Tv_rep pD k w) as H. cbn [tdg] in H. lia. Qed.
Lemma nat_lt_p4 n : N.of_nat n + 1 <= p4 n.
Proof. induction n as [|n IH]; [cbn; lia|]. rewrite pow4_S. lia. Qed.
Definition CanP (ka i : nat) : Prop := exists w, NF w /\ okW w /\ Tv w + 8 = 2 * sO ka i /\ (length w <= 2 * ka + 9)%nat.
Lemma CanP_word ka i w : (1 <= ka)%nat -> NF w -> okW w ->
  15 * Tv w + 88 + 320 * p4 ka = 2088 * 16 ^ N.of_nat i + 720 * (p4 ka * 16 ^ N.of_nat i) ->
  (length w <= 2 * ka + 9)%nat -> CanP ka i.
Proof.
  intros Hk Hn Hok ET Hl. exists w. split; [exact Hn|]. split; [exact Hok|]. split; [|exact Hl].
  pose proof (sO_15 ka i Hk) as S15. rewrite uK_p4 in S15. lia.
Qed.
Ltac nfw := repeat first [apply Tk_NF | assumption | apply NF_app; split | apply NF_rep; reflexivity | apply Forall_cons; [reflexivity|] | apply Forall_nil].
Definition cF0 (m : nat) : list ps := pC :: repeat pB m ++ [pA; pD; pA; pD].
Lemma can_F0 m : CanP (3 + m) 0.
Proof.
  set (t2 := [pA; pD; pA; pD]). set (t3 := repeat pB m ++ t2).
  assert (L3 : length t3 = (m + 4)%nat) by (unfold t3; rewrite length_app, repeat_length; reflexivity).
  assert (O2 : okW t2) by (cbn; lia).
  assert (O3 : okW t3) by (apply okW_NApre; [apply NA_rep; tauto | exact O2]).
  pose proof (Tv_rep pB m t2) as T3. fold t3 in T3. cbn [tdg length Tv t2] in T3.
  change (4 ^ N.of_nat 4) with 256 in T3. change (4 ^ N.of_nat 3) with 64 in T3. change (4 ^ N.of_nat 2) with 16 in T3. change (4 ^ N.of_nat 1) with 4 in T3. change (p4 5) with 1024 in T3.
  assert (X1 : p4 (S (m + 4)) = 1024 * p4 m) by (p4x (5 + m)%nat).
  assert (X2 : p4 (3 + m) = 64 * p4 m) by (p4x (3 + m)%nat).
  assert (TW : Tv (cF0 m) = 1024 * p4 m + Tv t3).
  { change (cF0 m) with (pC :: t3). cbn [Tv tdg]. rewrite L3. fold (p4 (S (m + 4))). lia. }
  apply (CanP_word (3 + m) 0 (cF0 m)); [lia | unfold cF0; constructor; [reflexivity|]; nfw | apply okW_x; [right; left; reflexivity | exact O3] | | change (cF0 m) with (pC :: t3); cbn [length]; lia].
  rewrite TW, X2. change (16 ^ N.of_nat 0) with 1. lia.
Qed.
Definition cA (i m : nat) : list ps := pB :: repeat pA (2 * i - 1) ++ repeat pB m ++ [pA; pD; pA; pC; pC] ++ Tk (i - 1).
Lemma can_A i m : (1 <= i)%nat -> CanP (2 * i + 2 + m) i.
Proof.
  intro Hi.
  set (t1 := Tk (i - 1)). set (t2 := [pA; pD; pA; pC; pC] ++ t1). set (t3 := repeat pB m ++ t2). set (t4 := repeat pA (2 * i - 1) ++ t3).
  assert (L1 : length t1 = (2 * i - 1)%nat) by (unfold t1; rewrite Tk_len; lia).
  assert (L2 : length t2 = (2 * i + 4)%nat) by (unfold t2; cbn [app length]; lia).
  assert (L3 : length t3 = (m + (2 * i + 4))%nat) by (unfold t3; rewrite length_app, repeat_length; lia).
  assert (L4 : length t4 = (2 * i - 1 + (m + (2 * i + 4)))%nat) by (unfold t4; rewrite length_app, repeat_length; lia).
  set (e := p4 (2 * i)). set (pm := p4 m). set (F := e * pm). set (H := e * F).
  pose proof (Tk_Tv (i - 1)) as T1. fold t1 in T1. replace (2 * (i - 1) + 2)%nat with (2 * i)%nat in T1 by lia. fold e in T1.
  assert (N3 : NF t3) by (unfold t3, t2, t1; nfw).
  assert (T2 : Tv t2 = 821 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1.
    assert (X0 : 4 ^ N.of_nat (S (S (S (S (S (2 * i - 1)))))) = 256 * e) by (p4x (4 + 2 * i)%nat).
    assert (X2 : 4 ^ N.of_nat (S (S (S (2 * i - 1)))) = 16 * e) by (p4x (2 + 2 * i)%nat).
    assert (X3 : 4 ^ N.of_nat (S (S (2 * i - 1))) = 4 * e) by (p4x (1 + 2 * i)%nat).
    assert (X4 : 4 ^ N.of_nat (S (2 * i - 1)) = e) by (unfold e; f_equal; (clear - Hi;lia)). clear - X0 X2 X3 X4 e t1;lia. }
  pose proof (Tv_rep pB m t2) as T3. fold t3 in T3. cbn [tdg] in T3. rewrite L2 in T3.
  assert (X5 : p4 (S (2 * i + 4)) = 1024 * e) by (p4x (5 + 2 * i)%nat).
  assert (X6 : p4 (S (m + (2 * i + 4))) = 1024 * F) by (p4x (5 + (2 * i + m))%nat).
  pose proof (Tv_rep pA (2 * i - 1) t3) as T4. fold t4 in T4. cbn [tdg] in T4. rewrite L3 in T4.
  assert (X7 : p4 (S (2 * i - 1 + (m + (2 * i + 4)))) = 256 * H) by (p4x (4 + (2 * i + (2 * i + m)))%nat).
  assert (TW : Tv (cA i m) = 512 * H + Tv t4).
  { change (cA i m) with (pB :: t4). cbn [Tv tdg]. rewrite L4. fold (p4 (S (2 * i - 1 + (m + (2 * i + 4))))). (clear - H X7 t4; lia). }
  assert (X9 : p4 (2 * i + 2 + m) = 16 * F) by (p4x (2 + (2 * i + m))%nat).
  assert (Pe : 1 <= e) by apply lin3e19_can.p4_pos. assert (Ppm : 1 <= pm) by apply lin3e19_can.p4_pos.
  assert (EF : e <= F) by (unfold F; rewrite <- (N.mul_1_r e) at 1; apply N.mul_le_mono_l; exact Ppm).
  assert (PF : pm <= F) by (unfold F; rewrite <- (N.mul_1_l pm) at 1; apply N.mul_le_mono_r; exact Pe).
  pose proof (nat_lt_p4 (2 * i)) as B1. fold e in B1. pose proof (nat_lt_p4 m) as B2. fold pm in B2.
  assert (O1 : okW t1) by apply Tk_ok.
  assert (O2 : okW t2).
  { unfold t2. cbn [app]. apply okW_Ax; [right; right; reflexivity | unfold t1; nfw | | cbn [length]; lia].
    apply okW_Ax; [right; left; reflexivity | unfold t1; nfw | | cbn [length]; lia].
    apply okW_x; [right; left; reflexivity | exact O1]. }
  assert (O3 : okW t3) by (apply okW_NApre; [apply NA_rep; tauto | exact O2]).
  assert (O4 : okW t4).
  { apply okW_runA; [exact N3 | exact O3|]. rewrite L3, X6. (clear - B1 B2 EF F PF T1 T2 T3 X5 X6 e pm t1 t2 t3; lia). }
  apply (CanP_word (2 * i + 2 + m) i (cA i m)); [(clear - EF F H Hi L1 L4 T1 T2 T3 T4 X5 X6 X7 e pm t1 t2 t3 t4; lia) | unfold cA; constructor; [reflexivity|]; nfw | apply okW_x; [left; reflexivity | exact O4] | | change (cA i m) with (pB :: t4); cbn [length]; (clear - Hi L3 L4 t3 t4; lia)].
  rewrite TW, X9, pow16_4. fold e. replace (16 * F * e) with (16 * H) by (unfold H; ring). (clear - F H T1 T2 T3 T4 X5 X6 X7 e pm t1 t2 t3 t4; lia).
Qed.
Lemma okW_AD r t2 : NF t2 -> okW t2 -> Tv t2 + 4 * N.of_nat (1 + (r + length t2)) + 7 <= p4 (S (r + length t2)) ->
  okW (pA :: repeat pD r ++ t2).
Proof.
  intros Hn Hok B. change (pA :: repeat pD r ++ t2) with (repeat pA 1 ++ (repeat pD r ++ t2)).
  apply okW_runA; [nfw | apply okW_NApre; [apply NA_rep; tauto | exact Hok]|].
  rewrite Tv_repD, length_app, repeat_length. exact B.
Qed.
Lemma Tv_AD r t2 : Tv (pA :: repeat pD r ++ t2) = 3 * p4 (S (r + length t2)) + Tv t2.
Proof. cbn [Tv tdg]. rewrite Tv_repD, length_app, repeat_length. reflexivity. Qed.
Lemma len_AD r t2 : length (pA :: repeat pD r ++ t2) = S (r + length t2).
Proof. cbn [length]. rewrite length_app, repeat_length. reflexivity. Qed.
Lemma NF_AD r t2 : NF t2 -> NF (pA :: repeat pD r ++ t2).
Proof. intro H. constructor; [reflexivity|]. nfw. Qed.
Lemma can_Bo1 i : (1 <= i)%nat -> CanP (2 * i + 1) i.
Proof.
  intro Hi. set (t1 := Tk (i - 1)). set (t2 := [pA; pC; pC] ++ t1).
  assert (L1 : length t1 = (2 * i - 1)%nat) by (unfold t1; rewrite Tk_len; lia).
  assert (L2 : length t2 = (2 * i + 2)%nat) by (unfold t2; cbn [app length]; lia).
  set (e := p4 (2 * i)). set (H := e * e).
  pose proof (Tk_Tv (i - 1)) as T1. fold t1 in T1. replace (2 * (i - 1) + 2)%nat with (2 * i)%nat in T1 by lia. fold e in T1.
  assert (N2 : NF t2) by (unfold t2, t1; nfw).
  assert (T2 : Tv t2 = 53 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1.
    assert (X2 : 4 ^ N.of_nat (S (S (S (2 * i - 1)))) = 16 * e) by (p4x (2 + 2 * i)%nat).
    assert (X3 : 4 ^ N.of_nat (S (S (2 * i - 1))) = 4 * e) by (p4x (1 + 2 * i)%nat).
    assert (X4 : 4 ^ N.of_nat (S (2 * i - 1)) = e) by (unfold e; f_equal; lia). lia. }
  assert (X7 : p4 (S (2 * i + (2 * i + 2))) = 64 * H) by (p4x (3 + (2 * i + 2 * i))%nat).
  assert (X9 : p4 (2 * i + 1) = 4 * e) by (p4x (1 + 2 * i)%nat).
  assert (Pe : 1 <= e) by apply lin3e19_can.p4_pos.
  assert (EH : e <= H) by (unfold H; rewrite <- (N.mul_1_l e) at 1; apply N.mul_le_mono_r; exact Pe).
  pose proof (nat_lt_p4 (2 * i)) as B1. fold e in B1.
  assert (O2 : okW t2).
  { unfold t2. cbn [app]. apply okW_Ax; [right; left; reflexivity | unfold t1; nfw | | cbn [length]; lia].
    apply okW_x; [right; left; reflexivity | apply Tk_ok]. }
  apply (CanP_word (2 * i + 1) i (pA :: repeat pD (2 * i) ++ t2)); [lia | apply NF_AD; exact N2 | apply okW_AD; [exact N2 | exact O2 | rewrite L2, X7; lia] | | rewrite len_AD, L2; lia].
  rewrite Tv_AD, L2, X7, X9, pow16_4. fold e. replace (4 * e * e) with (4 * H) by (unfold H; ring). lia.
Qed.
Lemma can_Bo2 j : (1 <= j)%nat -> CanP (2 * j + 1) (S j).
Proof.
  intro Hi. set (t1 := Tk j). set (t2 := [pB; pD; pC; pC] ++ t1).
  assert (L1 : length t1 = (2 * j + 1)%nat) by (unfold t1; rewrite Tk_len; lia).
  assert (L2 : length t2 = (2 * j + 5)%nat) by (unfold t2; cbn [app length]; lia).
  set (e := p4 (2 * j)). set (H := e * e).
  pose proof (Tk_Tv j) as T1. fold t1 in T1. assert (X1 : p4 (2 * j + 2) = 16 * e) by (p4x (2 + 2 * j)%nat). rewrite X1 in T1.
  assert (N2 : NF t2) by (unfold t2, t1; nfw).
  assert (T2 : Tv t2 = 2128 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1.
    assert (X0 : 4 ^ N.of_nat (S (S (S (S (2 * j + 1))))) = 1024 * e) by (p4x (5 + 2 * j)%nat).
    assert (X2 : 4 ^ N.of_nat (S (S (2 * j + 1))) = 64 * e) by (p4x (3 + 2 * j)%nat).
    assert (X3 : 4 ^ N.of_nat (S (2 * j + 1)) = 16 * e) by (p4x (2 + 2 * j)%nat). clear - X0 X2 X3 e t1;lia. }
  assert (X7 : p4 (S (2 * j - 1 + (2 * j + 5))) = 1024 * H) by (p4x (5 + (2 * j + 2 * j))%nat).
  assert (X9 : p4 (2 * j + 1) = 4 * e) by (p4x (1 + 2 * j)%nat).
  assert (X8 : p4 (2 * S j) = 16 * e) by (p4x (2 + 2 * j)%nat).
  assert (E16 : 16 <= e) by (unfold e; replace (2 * j)%nat with (2 + (2 * j - 2))%nat by (clear - Hi;lia); rewrite p4_add; pose proof (lin3e19_can.p4_pos (2 * j - 2)); change (p4 2) with 16; (clear - Hi;lia)).
  assert (EH : 16 * e <= H) by (unfold H; apply N.mul_le_mono_r; exact E16).
  pose proof (nat_lt_p4 (2 * j)) as B1. fold e in B1.
  assert (O2 : okW t2).
  { unfold t2. apply okW_NApre; [repeat constructor; unfold BCD; tauto | apply Tk_ok]. }
  apply (CanP_word (2 * j + 1) (S j) (pA :: repeat pD (2 * j - 1) ++ t2)); [(clear - Hi;lia) | apply NF_AD; exact N2 | apply okW_AD; [exact N2 | exact O2 | rewrite L2, X7; (clear - B1 E16 EH H T1 T2 e t1 t2;lia)] | | rewrite len_AD, L2; (clear - Hi;lia)].
  rewrite Tv_AD, L2, X7, X9, pow16_4, X8. replace (4 * e * (16 * e)) with (64 * H) by (unfold H; ring). clear - H T1 T2 e t1 t2;lia.
Qed.
Lemma can_Be1 i : (2 <= i)%nat -> CanP (2 * i) i.
Proof.
  intro Hi. set (t1 := Tk (i - 1)). set (t2 := [pC; pA; pC; pC] ++ t1).
  assert (L1 : length t1 = (2 * i - 1)%nat) by (unfold t1; rewrite Tk_len; lia).
  assert (L2 : length t2 = (2 * i + 3)%nat) by (unfold t2; cbn [app length]; lia).
  set (e := p4 (2 * i)). set (H := e * e).
  pose proof (Tk_Tv (i - 1)) as T1. fold t1 in T1. replace (2 * (i - 1) + 2)%nat with (2 * i)%nat in T1 by lia. fold e in T1.
  assert (N2 : NF t2) by (unfold t2, t1; nfw).
  assert (T2 : Tv t2 = 117 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1.
    assert (X0 : 4 ^ N.of_nat (S (S (S (S (2 * i - 1))))) = 64 * e) by (p4x (3 + 2 * i)%nat).
    assert (X2 : 4 ^ N.of_nat (S (S (S (2 * i - 1)))) = 16 * e) by (p4x (2 + 2 * i)%nat).
    assert (X3 : 4 ^ N.of_nat (S (S (2 * i - 1))) = 4 * e) by (p4x (1 + 2 * i)%nat).
    assert (X4 : 4 ^ N.of_nat (S (2 * i - 1)) = e) by (unfold e; f_equal; lia). clear - X0 X2 X3 X4 e t1;lia. }
  assert (X7 : p4 (S (2 * i - 2 + (2 * i + 3))) = 16 * H) by (p4x (2 + (2 * i + 2 * i))%nat).
  assert (E16 : 16 <= e) by (unfold e; replace (2 * i)%nat with (2 + (2 * i - 2))%nat by lia; rewrite p4_add; pose proof (lin3e19_can.p4_pos (2 * i - 2)); change (p4 2) with 16; lia).
  assert (EH : 16 * e <= H) by (unfold H; apply N.mul_le_mono_r; exact E16).
  pose proof (nat_lt_p4 (2 * i)) as B1. fold e in B1.
  assert (O2 : okW t2).
  { unfold t2. cbn [app]. apply okW_x; [right; left; reflexivity|].
    apply okW_Ax; [right; left; reflexivity | unfold t1; nfw | | cbn [length]; lia].
    apply okW_x; [right; left; reflexivity | apply Tk_ok]. }
  apply (CanP_word (2 * i) i (pA :: repeat pD (2 * i - 2) ++ t2)); [lia | apply NF_AD; exact N2 | apply okW_AD; [exact N2 | exact O2 | rewrite L2, X7; lia] | | rewrite len_AD, L2; lia].
  rewrite Tv_AD, L2, X7, pow16_4. fold e. fold H. lia.
Qed.
Lemma can_Be2 j : (2 <= j)%nat -> CanP (2 * j) (S j).
Proof.
  intro Hi. set (t1 := Tk j). set (t2 := [pB; pD; pB; pC] ++ t1).
  assert (L1 : length t1 = (2 * j + 1)%nat) by (unfold t1; rewrite Tk_len; lia).
  assert (L2 : length t2 = (2 * j + 5)%nat) by (unfold t2; cbn [app length]; lia).
  set (e := p4 (2 * j)). set (H := e * e).
  pose proof (Tk_Tv j) as T1. fold t1 in T1. assert (X1 : p4 (2 * j + 2) = 16 * e) by (p4x (2 + 2 * j)%nat). rewrite X1 in T1.
  assert (N2 : NF t2) by (unfold t2, t1; nfw).
  assert (T2 : Tv t2 = 2192 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1.
    assert (X0 : 4 ^ N.of_nat (S (S (S (S (2 * j + 1))))) = 1024 * e) by (p4x (5 + 2 * j)%nat).
    assert (X2 : 4 ^ N.of_nat (S (S (2 * j + 1))) = 64 * e) by (p4x (3 + 2 * j)%nat).
    assert (X3 : 4 ^ N.of_nat (S (2 * j + 1)) = 16 * e) by (p4x (2 + 2 * j)%nat). clear - X0 X2 X3 e t1;lia. }
  assert (X7 : p4 (S (2 * j - 2 + (2 * j + 5))) = 256 * H) by (p4x (4 + (2 * j + 2 * j))%nat).
  assert (X8 : p4 (2 * S j) = 16 * e) by (p4x (2 + 2 * j)%nat).
  assert (E16 : 16 <= e) by (unfold e; replace (2 * j)%nat with (2 + (2 * j - 2))%nat by (clear - Hi;lia); rewrite p4_add; pose proof (lin3e19_can.p4_pos (2 * j - 2)); change (p4 2) with 16; (clear - Hi;lia)).
  assert (EH : 16 * e <= H) by (unfold H; apply N.mul_le_mono_r; exact E16).
  pose proof (nat_lt_p4 (2 * j)) as B1. fold e in B1.
  assert (O2 : okW t2).
  { unfold t2. apply okW_NApre; [repeat constructor; unfold BCD; tauto | apply Tk_ok]. }
  apply (CanP_word (2 * j) (S j) (pA :: repeat pD (2 * j - 2) ++ t2)); [(clear - Hi;lia) | apply NF_AD; exact N2 | apply okW_AD; [exact N2 | exact O2 | rewrite L2, X7; (clear - B1 E16 EH H T1 T2 e t1 t2;lia)] | | rewrite len_AD, L2; (clear - Hi;lia)].
  rewrite Tv_AD, L2, X7, pow16_4, X8. replace (e * (16 * e)) with (16 * H) by (unfold H; ring). lia.
Qed.
Theorem CanP_all ka i : (3 <= ka)%nat -> (i < i0K ka)%nat -> CanP ka i.
Proof.
  intros Hk Hi. unfold i0K in Hi. pose proof (Nat.Div0.mul_div_le ka 2) as D1.
  destruct (Nat.eq_dec i 0) as [->|Hi0].
  { replace ka with (3 + (ka - 3))%nat by lia. apply can_F0. }
  destruct (le_lt_dec (2 * i + 2) ka) as [HA|HB].
  { replace ka with (2 * i + 2 + (ka - 2 * i - 2))%nat by lia. apply can_A. lia. }
  assert (C : (ka = 2 * i \/ ka = 2 * (i - 1) /\ 1 <= i \/ ka = 2 * i + 1 \/ ka = 2 * (i - 1) + 1 /\ 1 <= i)%nat) by lia.
  destruct C as [C|[[C C1]|[C|[C C1]]]].
  - rewrite C. apply can_Be1. lia.
  - rewrite C. replace i with (S (i - 1)) at 2 by lia. apply can_Be2. lia.
  - rewrite C. apply can_Bo1. lia.
  - rewrite C. replace i with (S (i - 1)) at 2 by lia. apply can_Bo2. lia.
Qed.
Lemma okW_repD k w : okW w -> okW (repeat pD k ++ w).
Proof. intro H. apply okW_NApre; [apply NA_rep; tauto | exact H]. Qed.
Section Can.
Variables (ka i : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hi : (i < i0K ka)%nat.
Let P := P0K ka.
Let Y := Cn P - GK ka i.
Let m := wK ka.
Let s := sO ka i.
Let V := 4 * p4 (S P) - 8 - 2 * Y.
Lemma c_SP : S P = (m + m)%nat.
Proof. pose proof (Pb_w ka Hk) as E. unfold PbK in E. fold P m in E. lia. Qed.
Lemma c_low : exists Nw, OldP ka i Nw.
Proof. exact (OldOK_all ka Hk i Hi). Qed.
Lemma c_Vmod : V mod p4 (S m) = 2 * s - 8 /\ 8 <= 2 * s /\ s < p4 m /\ Y mod 4 = 0 /\ Y < 2 * p4 (S P).
Proof.
  destruct c_low as [Nw HB]. assert (Hi' : (i <= S (i0K ka))%nat) by lia.
  pose proof (o_sW ka i Nw Hk Hi' HB) as SW. fold s m in SW.
  pose proof (o_mod4 ka i Nw Hk Hi' HB) as M4. fold P Y in M4.
  pose proof (o_lt ka i Hk Hi') as LT. fold P Y in LT.
  destruct (o_dec ka i Nw Hk Hi' HB) as (tt & Htt & ED). fold P Y s in ED. rewrite (o_Wm ka i Hk Hi') in ED. fold m in ED.
  assert (S8 : 8 <= 2 * s) by (unfold s, sO; lia).
  split; [|repeat split; assumption].
  assert (EP : p4 (S P) = p4 m * p4 m) by (rewrite c_SP; apply p4_add).
  set (W := Z.of_N (p4 m)) in *.
  assert (W1 : (1 <= W)%Z) by (unfold W; pose proof (lin3e19_can.p4_pos m); lia).
  assert (Bt : (2 * tt + 1 <= W)%Z).
  { destruct (Z_lt_le_dec (2 * tt) W) as [C|C]; [lia|exfalso].
    assert (X : (W * W <= 2 * tt * W)%Z) by (apply Z.mul_le_mono_nonneg_r; (clear - C W W1;lia)).
    apply N2Z.inj_lt in SW. fold W in SW. lia. }
  set (k := Z.to_N (W - 2 * tt - 1)).
  assert (HP : (1 <= P)%nat) by (unfold P, P0K; (clear - ED EP Htt LT M4 P S8 SW V W W1 Y m s;lia)).
  destruct (chunk_num P Y HP M4 LT) as (_ & _ & _ & C4 & _).
  assert (ZV : (Z.of_N V = 4 * (W * W) - 8 - 2 * Z.of_N Y)%Z).
  { unfold V. rewrite EP in C4 |- *. unfold W. rewrite <- N2Z.inj_mul. set (PP := p4 m * p4 m) in *. (clear - C4 ED EP HP Htt M4 P PP S8 SW W W1 Y m s; lia). }
  assert (EV : V = p4 (S m) * k + (2 * s - 8)).
  { apply N2Z.inj. rewrite N2Z.inj_add, N2Z.inj_mul, (N2Z.inj_sub _ _ S8), pow4_S, !N2Z.inj_mul.
    unfold k. rewrite Z2N.id by lia. fold W. rewrite ZV, ED.
    change (Z.of_N 4) with 4%Z. change (Z.of_N 2) with 2%Z. change (Z.of_N 8) with 8%Z. ring. }
  rewrite EV. rewrite N.add_comm, (N.mul_comm (p4 (S m)) k), N.Div0.mod_add. apply N.mod_small. rewrite pow4_S. clear - SW;lia.
Qed.
Lemma c_wm : (2 * ka + 9 <= m)%nat.
Proof. pose proof (wKN_eq ka) as EW. unfold wKN in EW. fold m in EW. pose proof (LpN_lin (ka - 2)). lia. Qed.
Lemma c_ok : okW (chB (N.to_nat (lin3e19_can.hOf P Y)) (lowW Y P)).
Proof.
  destruct c_Vmod as (EV & S8 & SW & M4 & LT).
  assert (HP : (1 <= P)%nat) by (unfold P, P0K; (clear - P; lia)).
  rewrite (chB_low P Y HP M4 LT). fold V.
  destruct (CanP_all ka i Hk Hi) as (w & Nw & Ow & Tw & Lw). fold s in Tw. pose proof c_wm as WM.
  assert (EL : lowW V m = repeat pD (m - length w) ++ w).
  { rewrite lin3r20_jumpc.lowW_mod, EV.
    replace (2 * s - 8) with (Tv ([] ++ repeat pD (m - length w) ++ w)) by (cbn [app]; rewrite Tv_repD; (clear - P Tw s; lia)).
    apply lowW_eq; [apply NF_app; split; [apply NF_rep; reflexivity | exact Nw] | rewrite length_app, repeat_length; (clear - Lw P WM m; lia)]. }
  destruct (lin3e19_can.lowW_hi m m V) as [u Eu]. rewrite <- c_SP in Eu.
  pose proof (lin3r20_jumpc.NF_lowW V (S P)) as NFV. pose proof (lowW_length V (S P)) as LV.
  rewrite Eu in NFV, LV |- *. rewrite EL in NFV, LV |- *.
  apply okW_ext; [exact NFV | apply okW_repD; exact Ow|].
  pose proof (lin3r14_win.sD_NF_bnd _ NFV) as B. rewrite LV in B.
  rewrite Tv_repD. rewrite length_app, repeat_length.
  replace (m - length w + length w)%nat with m by (clear - Lw P WM m; lia).
  assert (M3 : (3 <= m)%nat) by (clear - P WM m; lia). pose proof (p4_lin m M3) as PL. rewrite pow4_S.
  assert (ES : N.of_nat (S P) = 2 * N.of_nat m) by (rewrite c_SP; (clear - m;lia)). (clear - B ES P PL SW Tw m s; lia).
Qed.
Theorem old_can :
  rnd (Wk P (dK ka) (GK ka 0) i) = (blk (S P) (rk P (dK ka) (GK ka 0) i), false, true) /\
  (rk P (dK ka) (GK ka 0) i < Lp (S P))%nat.
Proof.
  destruct c_Vmod as (_ & _ & _ & M4 & LT).
  assert (HP : (1 <= P)%nat) by (unfold P, P0K; lia).
  destruct (chunk_num P Y HP M4 LT) as (C1 & _ & _ & _ & C5).
  destruct (C5 c_ok) as (D1 & D2 & _).
  unfold rk, Bk, Wk, wk, hk, Yk. rewrite (gk_GK ka Hk 0 i). cbn [Nat.add]. fold P Y.
  split; [rewrite C1; f_equal; f_equal; exact D1 | exact D2].
Qed.
End Can.
Definition rkA (ka i : nat) : nat := rk (P0K ka) (dK ka) (GK ka 0) i.
Lemma chk_snd ka i : snd (chk ka i) = Wk (P0K ka) (dK ka) (GK ka 0) i.
Proof. reflexivity. Qed.
Theorem chk_can ka nn i : (3 <= ka)%nat -> fitsK ka nn -> (i <= i0K ka + nn)%nat ->
  rnd (snd (chk ka i)) = (blk (S (P0K ka)) (rkA ka i), false, true) /\ (rkA ka i < Lp (S (P0K ka)))%nat.
Proof.
  intros Hk Hfit Hi. destruct (le_lt_dec (i0K ka) i) as [Hr|Ho]; [|exact (old_can ka i Hk Ho)].
  assert (Hsh : forall a, Wk (P0K ka) (dK ka) (G0K ka) a = Wk (P0K ka) (dK ka) (GK ka 0) (i0K ka + a) /\
                          rk (P0K ka) (dK ka) (G0K ka) a = rk (P0K ka) (dK ka) (GK ka 0) (i0K ka + a)).
  { intro a. unfold Wk, rk, Bk, wk, hk, Yk, G0K. rewrite (gk_GK ka Hk (i0K ka) a), (gk_GK ka Hk 0 (i0K ka + a)). split; reflexivity. }
  pose proof Hfit as [H1 _].
  set (a := (i - i0K ka)%nat). assert (Ei : i = (i0K ka + a)%nat) by (unfold a; lia).
  rewrite chk_snd. unfold rkA. rewrite Ei. destruct (Hsh a) as [<- <-].
  destruct (Nat.eq_dec a 0) as [E0|N0].
  - destruct (lin3e21_chk.resB_e19 (P0K ka) (ka + 3) (ka + 3) (dK ka) (G0K ka) nn (nn - 1) (kcK ka) (resB_ok ka nn Hk Hfit) 0%nat ltac:(lia))
      as (Ch & _). rewrite E0. destruct Ch as (Ha & Hr' & _). split; assumption.
  - destruct (lin3e21_chk.resB_e19 (P0K ka) (ka + 3) (ka + 3) (dK ka) (G0K ka) nn (nn - 1) (kcK ka) (resB_ok ka nn Hk Hfit) (a - 1)%nat ltac:(unfold a; lia))
      as (_ & Ch & _). replace (S (a - 1)) with a in Ch by lia. destruct Ch as (Ha & Hr' & _). split; assumption.
Qed.
End lin3e79_can.

Module lin3e79_pop.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3m3_child lin3e35_kap lin3e35_hcr lin3e36_res
 lin3e21_res lin3e78_old lin3e36_resK lin3e16_turn lin3e16_res lin3e79_can.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma chk_shift ka a : 3 <= ka ->
  chk ka (i0K ka + a) = (nk (P0K ka) (dK ka) (G0K ka) a, Wk (P0K ka) (dK ka) (G0K ka) a) /\
  rkA ka (i0K ka + a) = rk (P0K ka) (dK ka) (G0K ka) a.
Proof.
  intro Hk. unfold chk, rkA, nk, Wk, rk, Bk, wk, hk, Yk, G0K.
  rewrite (gk_GK ka Hk (i0K ka) a), (gk_GK ka Hk 0 (i0K ka + a)). split; reflexivity.
Qed.
Theorem pop_pair ka nn i ct P1 (sf : N) uf (inc : N) cEc l Ktop W0 r0 G2 g Z :
  3 <= ka -> fitsK ka nn -> S i <= i0K ka + nn ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  lin3m3_child.childChk (P0K ka) (N.of_nat (rkA ka (S i))) (N.of_nat (3 * rkA ka i + fst (chk ka i) + 2)) ct = Some (P1, sf, uf, inc, cEc) ->
  (sf <= 2 * LpN P1)%N ->
  (lin3d25_comp.Uout (P0K ka) + lin3d27_death.Kd (P0K ka) + Z.of_nat uf <= Z.of_nat G2)%Z ->
  Z.of_nat g = (Z.of_nat G2 - (lin3d25_comp.Uout (P0K ka) + lin3d27_death.Kd (P0K ka) + Z.of_nat uf))%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S (P0K ka)) tE) (rkA ka i) (rkA ka i) + lin3m2_ahalf.cOv (S (P0K ka)) + (cEc + G2))) *> Z ->
  P1 = 2 * P0K ka + 3 /\
  lin3w_wipe.CHr (resN l [chk ka i; chk ka (S i)]) Ktop W0 r0 -[tm]->+
  cfgR l (N.to_nat inc + (3 + fst (chk ka (S i)))) (enc (phiO P1 (N.to_nat sf))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros Hk Hfit Hi HK HW HC Hsf HU Hg HZ.
  destruct (chk_can ka nn i Hk Hfit ltac:(lia)) as [Ha Hr]. destruct (chk_can ka nn (S i) Hk Hfit Hi) as [Hb _].
  rewrite <- (Nat2N.id (rkA ka (S i))) in Hb.
  destruct (e16_turn (P0K ka) (snd (chk ka i)) (rkA ka i) (fst (chk ka i)) (snd (chk ka (S i))) _ _ (fst (chk ka (S i)))
              ct P1 sf uf inc cEc l [] Ktop W0 r0 G2 g Z HK HW Ha Hb Hr (Nat2N.id _) HC Hsf HU Hg HZ) as (E1 & _ & _ & Run).
  split; [exact E1 | exact Run].
Qed.
End lin3e79_pop.

Module lin3e89_pop.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3m3_child lin3e16_child lin3e35_kap lin3e35_hcr
 lin3e36_res lin3e21_res lin3e78_old lin3e36_resK lin3e16_turn lin3e16_res lin3e79_can lin3e79_pop lin3e89_arr lin3e35_cst lin3r19_jump.
Local Open Scope Z_scope.
Definition sA (ka a : nat) : Z := sA45 ka a / 45.
Definition nA (ka a : nat) : Z := nA3 ka a / 3.
Definition roomK (ka a : nat) : Z := 2 * gZ ka a + 6 * pZ ka + 30 + 8 * Z.of_N (LpN (P0K ka)).
Lemma usedF_top ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  Z.of_nat (usedF (FE (S (P0K ka)) tE) (rkA ka (i0K ka + a)) (rkA ka (i0K ka + a))) = 2 * gZ ka a + 9 * pZ ka + 21.
Proof.
  intros Hk Hfit Ha.
  destruct (chk_shift ka a Hk) as [_ E2]. rewrite E2.
  destruct (chunk_top ka nn a Hk Hfit Ha) as [Ec Hr].
  destruct (pair_facts ka nn a Hk Hfit Ha) as (R1 & _).
  set (rho := rk (P0K ka) (dK ka) (G0K ka) a) in *.
  rewrite <- nat_N_Z, <- usedFN_eq.
  rewrite (used_psi (FE (S (P0K ka)) tE) (N.of_nat rho) (N.of_nat rho) (or_introl eq_refl)); [| |lia].
  - rewrite N.sub_diag, (psiE_K ka Hk), psiE_cells, Ec. unfold pZ in *. lia.
  - cbn [maxSN]. rewrite LpN_eq. lia.
Qed.
Theorem pop_arr ka nn a l Ktop W0 r0 (R g : nat) Z :
  (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^R *> Z ->
  Z.of_nat R = Z.of_nat g + roomK ka a ->
  lin3w_wipe.CHr (resN l [chk ka (i0K ka + a); chk ka (S (i0K ka + a))]) Ktop W0 r0 -[tm]->+
  cfgR l (Z.to_nat (nA ka a)) (enc (phiO (2 * P0K ka + 3) (Z.to_nat (sA ka a)))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros Hk Hfit Ha HK HW HR ER.
  destruct (arr_cert ka nn a Hk Hfit Ha) as (ct & sf & inc & Hc & Hsf & Es & En & _).
  destruct (chk_shift ka a Hk) as [E1 E2]. destruct (chk_shift ka (S a) Hk) as [E3 E4].
  replace (i0K ka + S a)%nat with (S (i0K ka + a)) in E3, E4 by lia.
  pose proof (U16_K ka Hk) as EU. unfold lin3e16_turn.U16 in EU. pose proof (hu_K ka Hk) as HU0. unfold lin3e16_turn.U16 in HU0.
  pose proof (usedF_top ka nn a Hk Hfit Ha) as EUs. pose proof (cOv_K ka Hk) as EcOv.
  set (U := (lin3d25_comp.Uout (P0K ka) + lin3d27_death.Kd (P0K ka) + 4)%Z) in *.
  set (G2 := (g + Z.to_nat U)%nat).
  assert (HC : lin3m3_child.childChk (P0K ka) (N.of_nat (rkA ka (S (i0K ka + a))))
                 (N.of_nat (3 * rkA ka (i0K ka + a) + fst (chk ka (i0K ka + a)) + 2)) ct =
               Some ((2 * P0K ka + 3)%nat, sf, 4%nat, inc, 4%nat)).
  { rewrite E2, E4, E1. cbn [fst]. exact Hc. }
  assert (HZ : rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S (P0K ka)) tE) (rkA ka (i0K ka + a)) (rkA ka (i0K ka + a)) + lin3m2_ahalf.cOv (S (P0K ka)) + (4 + G2))) *> Z).
  { rewrite HR. f_equal. f_equal. unfold roomK in ER. unfold G2. rewrite EcOv. unfold pZ in *. lia. }
  destruct (pop_pair ka nn (i0K ka + a) ct _ sf 4 inc 4 l Ktop W0 r0 G2 g Z Hk Hfit ltac:(lia) HK HW HC Hsf
              ltac:(unfold G2; fold U; lia) ltac:(unfold G2; fold U; lia) HZ) as [_ Run].
  replace (Z.to_nat (nA ka a)) with (N.to_nat inc + (3 + fst (chk ka (S (i0K ka + a)))))%nat.
  2:{ unfold nA. rewrite <- En, Z.mul_comm, Z.div_mul by lia. rewrite E3. cbn [fst]. lia. }
  replace (Z.to_nat (sA ka a)) with (N.to_nat sf).
  2:{ unfold sA. rewrite <- Es, Z.mul_comm, Z.div_mul by lia. lia. }
  exact Run.
Qed.
End lin3e89_pop.

Module lin3e89_e83.
Import lin3b1_jump lin3e35_kap lin3e35_hcr lin3e36_ar lin3e36_res lin3e36_resK lin3e83_law lin3e89_dig lin3e89_arr.
Local Open Scope Z_scope.
Definition dE (ka : nat) : Z := eAK ka + eBK ka - 13.
Lemma dE_low ka : (3 <= ka <= 6)%nat -> dE ka = 0.
Proof. intro H. do 3 (destruct ka as [|ka]; [lia|]). do 4 (destruct ka as [|ka]; [reflexivity|]). lia. Qed.
Lemma dE_even ka : (3 <= ka)%nat -> Nat.even ka = true -> dE ka = 0.
Proof.
  intros H Ev. do 3 (destruct ka as [|ka]; [lia|]). do 5 (destruct ka as [|ka]; [first [reflexivity | discriminate]|]).
  unfold dE, eAK, eBK. rewrite Ev. reflexivity.
Qed.
Lemma dE_odd ka : (7 <= ka)%nat -> Nat.even ka = false -> dE ka = -3.
Proof.
  intros H Ev. do 7 (destruct ka as [|ka]; [lia|]). destruct ka as [|ka]; [reflexivity|].
  unfold dE, eAK, eBK. rewrite Ev. reflexivity.
Qed.
Lemma p2_split x c : 0 <= x -> 0 <= c -> p2 (x + c) = 2 ^ x * 2 ^ c.
Proof. intros. rewrite p2_pow, Z.pow_add_r by lia. reflexivity. Qed.
Definition price_at ka i :=
 29*Z.of_N (GK ka i)+2*dZK ka-3*pZ ka-11.
Definition room_at ka i :=
 2*Z.of_N (GK ka i)+6*pZ ka+30+8*Z.of_N (LpN (P0K ka)).
Definition fee15 ka i :=
 22*(fZ ka*fZ ka)-30*(fZ ka*price_at ka i)+90*pZ ka+98.
Theorem all_indices ka i : (3<=ka)%nat ->
 fee15 ka i=sArr45 ka i+15*pK ka-15*Z.of_nat ka-135 /\
 5*(57*Z.of_N (GK ka i)+3*dZK ka+2*fZ ka+21*pZ ka+103-3*eXK ka)=
    nArr15 ka i-15*dE ka /\
 15*(room_at ka i+2)=tgArr15 ka i.
Proof.
 intro Hk. unfold fee15,price_at,room_at,sArr45,nArr15,tgArr15,
   fZ,dZK,wZ,eXK,dE.
 rewrite (GKZ ka Hk), (dZ ka Hk). unfold Gz, dz, cz, cqK, lin3e83_law.uK, pK, pZ. cbv zeta.
  assert (EP : Z.of_nat (P0K ka) = 23 * Z.of_N (lK ka) + 4) by (unfold P0K; lia).
  assert (Eu : 4 ^ Z.of_nat ka = 3 * Z.of_N (lK ka) + 1) by (apply lK_Z; lia).
  assert (EW : Z.of_N (WK ka) = 2 ^ (Z.of_nat (P0K ka) + 1)).
  { rewrite N2Z.inj_pow, nat_N_Z. unfold PbK. f_equal. lia. }
  assert (EE : Z.of_N (16 ^ N.of_nat i) = 2 ^ (4 * Z.of_nat i)).
  { rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 16) with (2 ^ 4). rewrite <- Z.pow_mul_r by lia. reflexivity. }
  assert (EA : 5 * Z.of_N (Ai i) + 1 = Z.of_N (16 ^ N.of_nat i)) by (pose proof (Ai_5 i); lia).
  assert (EL : 3 * Z.of_N (LpN (P0K ka)) + 1 = Z.of_N (WK ka) * Z.of_N (WK ka)).
  { rewrite <- (WWZ ka Hk). symmetry. apply pow4_L. }
  set (p := Z.of_nat (P0K ka)) in *. set (e := 4 * Z.of_nat i) in *.
  assert (Hp : 0 <= p) by (unfold p; lia). assert (He : 0 <= e) by (unfold e; lia).
  replace (4 * p + 9) with ((p + 1) + ((p + 1) + ((p + 1) + ((p + 1) + 5)))) by ring.
  replace (3 * p + 9 + e) with ((p + 1) + ((p + 1) + ((p + 1) + (e + 6)))) by ring.
  replace (3 * p + 7) with ((p + 1) + ((p + 1) + ((p + 1) + 4))) by ring.
  replace (2 * p + 7 + e) with ((p + 1) + ((p + 1) + (e + 5))) by ring.
  replace (2 * p + 9) with ((p + 1) + ((p + 1) + 7)) by ring.
  replace (2 * p + 5) with ((p + 1) + ((p + 1) + 3)) by ring.
  replace (p + 4 + e) with ((p + 1) + (e + 3)) by ring.
  replace (p + 4) with ((p + 1) + 3) by ring.
  replace (p + 5 + e) with ((p + 1) + (e + 4)) by ring.
  replace (p + 3) with ((p + 1) + 2) by ring.
  rewrite !p2_split by (clear - EP Eu He Hp e p;lia). rewrite !Z.pow_add_r by (clear - EP Eu He Hp e p;lia).
  rewrite Z.pow_add_r in EW by lia. rewrite <- EW, <- EE. rewrite Eu.
  set (W := Z.of_N (WK ka)) in *. set (l := Z.of_N (lK ka)) in *.
  set (A := Z.of_N (Ai i)) in *. set (L := Z.of_N (LpN (P0K ka))) in *.
  change (2 ^ 2) with 4. change (2 ^ 3) with 8. change (2 ^ 4) with 16. change (2 ^ 5) with 32. change (2 ^ 6) with 64. change (2 ^ 7) with 128.
  rewrite EP. rewrite <- EA.
  split; [ring|]. split; [ring|].
  assert (EL3 : 15 * (8 * L) = 40 * (W * W) - 40) by lia.
  transitivity (15 * (2 * (2 * (348 + 120 * (3 * l + 1)) * W * (5 * A + 1) - 2 * W + (348 + 120 * (3 * l + 1)) * A - 29 * l + 61) + 6 * (23 * l + 4) + 30 + 2) + (40 * (W * W) - 40)).
  - rewrite <- EL3. ring.
  - ring.
Qed.
Theorem arr_e83 ka a : (3 <= ka)%nat ->
  sA45 ka a = sArr45 ka (i0K ka + a) + 15 * dE ka /\
  5 * nA3 ka a = nArr15 ka (i0K ka + a) - 15 * dE ka /\
  15 * (lin3e89_pop.roomK ka a + 2) = tgArr15 ka (i0K ka + a).
Proof.
  intro Hk. destruct (all_indices ka (i0K ka + a) Hk) as (A & B & C). unfold fee15, price_at, room_at in *.
  unfold sA45, nA3, lin3e89_pop.roomK, KzK, gZ. split; [|split]; unfold dE, eXK in *; unfold pZ, pK in *; lia.
Qed.
Lemma dE_cases ka : (3 <= ka)%nat -> dE ka = 0 \/ dE ka = -3.
Proof.
  intro H. destruct (Nat.even ka) eqn:Ev; [left; apply dE_even; assumption|].
  destruct (le_lt_dec ka 6) as [L|L]; [left; apply dE_low; lia | right; apply dE_odd; [lia | exact Ev]].
Qed.
Theorem arr_vals_e83 ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  3 * (lin3e89_pop.sA ka a - sArr ka (i0K ka + a)) = dE ka /\
  lin3e89_pop.nA ka a = nArr ka (i0K ka + a) - dE ka /\
  3 * lin3e89_pop.sA ka a + lin3e89_pop.nA ka a + 6 = tok1 ka (i0K ka + a) /\
  lin3e89_pop.roomK ka a + 2 = tgArr ka (i0K ka + a).
Proof.
  intros Hk Hfit Ha.
  destruct (arr_cert ka nn a Hk Hfit Ha) as (ct & sf & inc & _ & _ & Es & En & _).
  destruct (arr_e83 ka a Hk) as (E1 & E2 & E3).
  set (n := Z.of_N inc + 3 + Z.of_nat (lin3e21_res.nk (P0K ka) (dK ka) (G0K ka) (S a))) in *.
  assert (S1 : lin3e89_pop.sA ka a = Z.of_N sf) by (unfold lin3e89_pop.sA; rewrite <- Es, Z.mul_comm; apply Z.div_mul; lia).
  assert (N1 : lin3e89_pop.nA ka a = n) by (unfold lin3e89_pop.nA; rewrite <- En, Z.mul_comm; apply Z.div_mul; lia).
  assert (T1 : tgArr ka (i0K ka + a) = lin3e89_pop.roomK ka a + 2) by (unfold tgArr; rewrite <- E3, Z.mul_comm; apply Z.div_mul; lia).
  unfold tok1.
  destruct (dE_cases ka Hk) as [D|D]; rewrite D in *.
  - assert (S2 : sArr ka (i0K ka + a) = Z.of_N sf).
    { unfold sArr. replace (sArr45 ka (i0K ka + a)) with (Z.of_N sf * 45) by lia. apply Z.div_mul. lia. }
    assert (N2 : nArr ka (i0K ka + a) = n).
    { unfold nArr. replace (nArr15 ka (i0K ka + a)) with (n * 15) by lia. apply Z.div_mul. lia. }
    rewrite S1, N1, S2, N2, T1. repeat split; lia.
  - assert (S2 : sArr ka (i0K ka + a) = Z.of_N sf + 1).
    { unfold sArr. replace (sArr45 ka (i0K ka + a)) with ((Z.of_N sf + 1) * 45) by lia. apply Z.div_mul. lia. }
    assert (N2 : nArr ka (i0K ka + a) = n - 3).
    { unfold nArr. replace (nArr15 ka (i0K ka + a)) with ((n - 3) * 15) by lia. apply Z.div_mul. lia. }
    rewrite S1, N1, S2, N2, T1. repeat split; lia.
Qed.
End lin3e89_e83.
