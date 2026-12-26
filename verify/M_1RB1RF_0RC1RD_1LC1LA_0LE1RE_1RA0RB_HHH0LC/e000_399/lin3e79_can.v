From L3 Require lin3e19_can lin3r14_win lin3r20_jumpc.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e21_chk lin3s7_blk lin3e23_seq lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e72_word lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e21_pass lin3e78_old lin3e36_word lin3e78_word.
Local Open Scope Z_scope.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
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
  assert (N1 : NF t1) by apply Tk_NF.
  assert (N2 : NF t2) by (unfold t2, t1; nfw).
  assert (N3 : NF t3) by (unfold t3, t2, t1; nfw).
  assert (T2 : Tv t2 = 821 * e + Tv t1).
  { unfold t2. cbn [app Tv tdg length]. rewrite L1.
    assert (X0 : 4 ^ N.of_nat (S (S (S (S (S (2 * i - 1)))))) = 256 * e) by (p4x (4 + 2 * i)%nat).
    assert (X2 : 4 ^ N.of_nat (S (S (S (2 * i - 1)))) = 16 * e) by (p4x (2 + 2 * i)%nat).
    assert (X3 : 4 ^ N.of_nat (S (S (2 * i - 1))) = 4 * e) by (p4x (1 + 2 * i)%nat).
    assert (X4 : 4 ^ N.of_nat (S (2 * i - 1)) = e) by (unfold e; f_equal; lia). lia. }
  pose proof (Tv_rep pB m t2) as T3. fold t3 in T3. cbn [tdg] in T3. rewrite L2 in T3.
  assert (X5 : p4 (S (2 * i + 4)) = 1024 * e) by (p4x (5 + 2 * i)%nat).
  assert (X6 : p4 (S (m + (2 * i + 4))) = 1024 * F) by (p4x (5 + (2 * i + m))%nat).
  pose proof (Tv_rep pA (2 * i - 1) t3) as T4. fold t4 in T4. cbn [tdg] in T4. rewrite L3 in T4.
  assert (X7 : p4 (S (2 * i - 1 + (m + (2 * i + 4)))) = 256 * H) by (p4x (4 + (2 * i + (2 * i + m)))%nat).
  assert (TW : Tv (cA i m) = 512 * H + Tv t4).
  { change (cA i m) with (pB :: t4). cbn [Tv tdg]. rewrite L4. fold (p4 (S (2 * i - 1 + (m + (2 * i + 4))))). lia. }
  assert (X9 : p4 (2 * i + 2 + m) = 16 * F) by (p4x (2 + (2 * i + m))%nat).
  assert (Pe : 1 <= e) by apply lin3e19_can.p4_pos. assert (Ppm : 1 <= pm) by apply lin3e19_can.p4_pos.
  assert (EF : e <= F) by (unfold F; rewrite <- (N.mul_1_r e) at 1; apply N.mul_le_mono_l; exact Ppm).
  assert (PF : pm <= F) by (unfold F; rewrite <- (N.mul_1_l pm) at 1; apply N.mul_le_mono_r; exact Pe).
  assert (FH : F <= H) by (unfold H; rewrite <- (N.mul_1_l F) at 1; apply N.mul_le_mono_r; exact Pe).
  pose proof (nat_lt_p4 (2 * i)) as B1. fold e in B1. pose proof (nat_lt_p4 m) as B2. fold pm in B2.
  assert (O1 : okW t1) by apply Tk_ok.
  assert (O2 : okW t2).
  { unfold t2. cbn [app]. apply okW_Ax; [right; right; reflexivity | unfold t1; nfw | | cbn [length]; lia].
    apply okW_Ax; [right; left; reflexivity | unfold t1; nfw | | cbn [length]; lia].
    apply okW_x; [right; left; reflexivity | exact O1]. }
  assert (O3 : okW t3) by (apply okW_NApre; [apply NA_rep; tauto | exact O2]).
  assert (O4 : okW t4).
  { apply okW_runA; [exact N3 | exact O3|]. rewrite L3, X6. lia. }
  apply (CanP_word (2 * i + 2 + m) i (cA i m)); [lia | unfold cA; constructor; [reflexivity|]; nfw | apply okW_x; [left; reflexivity | exact O4] | | change (cA i m) with (pB :: t4); cbn [length]; lia].
  rewrite TW, X9, pow16_4. fold e. replace (16 * F * e) with (16 * H) by (unfold H; ring). lia.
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
    assert (X3 : 4 ^ N.of_nat (S (2 * j + 1)) = 16 * e) by (p4x (2 + 2 * j)%nat). lia. }
  assert (X7 : p4 (S (2 * j - 1 + (2 * j + 5))) = 1024 * H) by (p4x (5 + (2 * j + 2 * j))%nat).
  assert (X9 : p4 (2 * j + 1) = 4 * e) by (p4x (1 + 2 * j)%nat).
  assert (X8 : p4 (2 * S j) = 16 * e) by (p4x (2 + 2 * j)%nat).
  assert (Pe : 1 <= e) by apply lin3e19_can.p4_pos.
  assert (E16 : 16 <= e) by (unfold e; replace (2 * j)%nat with (2 + (2 * j - 2))%nat by lia; rewrite p4_add; pose proof (lin3e19_can.p4_pos (2 * j - 2)); change (p4 2) with 16; lia).
  assert (EH : 16 * e <= H) by (unfold H; apply N.mul_le_mono_r; exact E16).
  pose proof (nat_lt_p4 (2 * j)) as B1. fold e in B1.
  assert (O2 : okW t2).
  { unfold t2. apply okW_NApre; [repeat constructor; unfold BCD; tauto | apply Tk_ok]. }
  apply (CanP_word (2 * j + 1) (S j) (pA :: repeat pD (2 * j - 1) ++ t2)); [lia | apply NF_AD; exact N2 | apply okW_AD; [exact N2 | exact O2 | rewrite L2, X7; lia] | | rewrite len_AD, L2; lia].
  rewrite Tv_AD, L2, X7, X9, pow16_4, X8. replace (4 * e * (16 * e)) with (64 * H) by (unfold H; ring). lia.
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
    assert (X4 : 4 ^ N.of_nat (S (2 * i - 1)) = e) by (unfold e; f_equal; lia). lia. }
  assert (X7 : p4 (S (2 * i - 2 + (2 * i + 3))) = 16 * H) by (p4x (2 + (2 * i + 2 * i))%nat).
  assert (Pe : 1 <= e) by apply lin3e19_can.p4_pos.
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
    assert (X3 : 4 ^ N.of_nat (S (2 * j + 1)) = 16 * e) by (p4x (2 + 2 * j)%nat). lia. }
  assert (X7 : p4 (S (2 * j - 2 + (2 * j + 5))) = 256 * H) by (p4x (4 + (2 * j + 2 * j))%nat).
  assert (X8 : p4 (2 * S j) = 16 * e) by (p4x (2 + 2 * j)%nat).
  assert (Pe : 1 <= e) by apply lin3e19_can.p4_pos.
  assert (E16 : 16 <= e) by (unfold e; replace (2 * j)%nat with (2 + (2 * j - 2))%nat by lia; rewrite p4_add; pose proof (lin3e19_can.p4_pos (2 * j - 2)); change (p4 2) with 16; lia).
  assert (EH : 16 * e <= H) by (unfold H; apply N.mul_le_mono_r; exact E16).
  pose proof (nat_lt_p4 (2 * j)) as B1. fold e in B1.
  assert (O2 : okW t2).
  { unfold t2. apply okW_NApre; [repeat constructor; unfold BCD; tauto | apply Tk_ok]. }
  apply (CanP_word (2 * j) (S j) (pA :: repeat pD (2 * j - 2) ++ t2)); [lia | apply NF_AD; exact N2 | apply okW_AD; [exact N2 | exact O2 | rewrite L2, X7; lia] | | rewrite len_AD, L2; lia].
  rewrite Tv_AD, L2, X7, pow16_4, X8. replace (e * (16 * e)) with (16 * H) by (unfold H; ring). lia.
Qed.
Theorem CanP_all ka i : (3 <= ka)%nat -> (i < i0K ka)%nat -> CanP ka i.
Proof.
  intros Hk Hi. unfold i0K in Hi. pose proof (Nat.Div0.mul_div_le ka 2) as D1.
  assert (D2 : (ka < 2 * (ka / 2) + 2)%nat).
  { pose proof (Nat.div_mod_eq ka 2) as E. pose proof (Nat.mod_upper_bound ka 2 ltac:(lia)). lia. }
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
  destruct c_low as [Nw HB]. assert (Hi' : (i <= i0K ka)%nat) by lia.
  pose proof (o_sW ka i Nw Hk Hi' HB) as SW. fold s m in SW.
  pose proof (o_mod4 ka i Nw Hk Hi' HB) as M4. fold P Y in M4.
  pose proof (o_lt ka i Hk Hi') as LT. fold P Y in LT.
  destruct (o_dec ka i Nw Hk Hi' HB) as (tt & Htt & ED). fold P Y s in ED. rewrite (o_Wm ka i Hk Hi') in ED. fold m in ED.
  assert (S8 : 8 <= 2 * s) by (unfold s, sO; lia).
  split; [|repeat split; assumption].
  assert (EP : p4 (S P) = p4 m * p4 m) by (rewrite c_SP; apply p4_add).
  set (W := Z.of_N (p4 m)) in *.
  assert (W1 : (1 <= W)%Z) by (unfold W; pose proof (lin3e19_can.p4_pos m); lia).
  assert (LZ : (Z.of_N Y < 2 * (W * W))%Z).
  { apply N2Z.inj_lt in LT. rewrite EP in LT. rewrite N2Z.inj_mul, N2Z.inj_mul in LT. exact LT. }
  assert (Bt : (2 * tt + 1 <= W)%Z).
  { destruct (Z_lt_le_dec (2 * tt) W) as [C|C]; [lia|exfalso].
    assert (X : (W * W <= 2 * tt * W)%Z) by (apply Z.mul_le_mono_nonneg_r; lia).
    apply N2Z.inj_lt in SW. fold W in SW. lia. }
  set (k := Z.to_N (W - 2 * tt - 1)).
  assert (HP : (1 <= P)%nat) by (unfold P, P0K; lia).
  destruct (chunk_num P Y HP M4 LT) as (_ & _ & _ & C4 & _).
  assert (ZV : (Z.of_N V = 4 * (W * W) - 8 - 2 * Z.of_N Y)%Z).
  { unfold V. rewrite EP in C4 |- *. unfold W. rewrite <- N2Z.inj_mul. set (PP := p4 m * p4 m) in *. lia. }
  assert (EV : V = p4 (S m) * k + (2 * s - 8)).
  { apply N2Z.inj. rewrite N2Z.inj_add, N2Z.inj_mul, (N2Z.inj_sub _ _ S8), pow4_S, !N2Z.inj_mul.
    unfold k. rewrite Z2N.id by lia. fold W. rewrite ZV, ED.
    change (Z.of_N 4) with 4%Z. change (Z.of_N 2) with 2%Z. change (Z.of_N 8) with 8%Z. ring. }
  rewrite EV. rewrite N.add_comm, (N.mul_comm (p4 (S m)) k), N.Div0.mod_add. apply N.mod_small. rewrite pow4_S. lia.
Qed.
Lemma c_wm : (2 * ka + 9 <= m)%nat.
Proof. pose proof (wKN_eq ka) as EW. unfold wKN in EW. fold m in EW. pose proof (LpN_lin (ka - 2)). lia. Qed.
Lemma c_ok : okW (chB (N.to_nat (lin3e19_can.hOf P Y)) (lowW Y P)).
Proof.
  destruct c_Vmod as (EV & S8 & SW & M4 & LT).
  assert (HP : (1 <= P)%nat) by (unfold P, P0K; lia).
  rewrite (chB_low P Y HP M4 LT). fold V.
  destruct (CanP_all ka i Hk Hi) as (w & Nw & Ow & Tw & Lw). fold s in Tw. pose proof c_wm as WM.
  assert (EL : lowW V m = repeat pD (m - length w) ++ w).
  { rewrite lin3r20_jumpc.lowW_mod, EV.
    replace (2 * s - 8) with (Tv ([] ++ repeat pD (m - length w) ++ w)) by (cbn [app]; rewrite Tv_repD; lia).
    apply lowW_eq; [apply NF_app; split; [apply NF_rep; reflexivity | exact Nw] | rewrite length_app, repeat_length; lia]. }
  destruct (lin3e19_can.lowW_hi m m V) as [u Eu]. rewrite <- c_SP in Eu.
  pose proof (lin3r20_jumpc.NF_lowW V (S P)) as NFV. pose proof (lowW_length V (S P)) as LV.
  rewrite Eu in NFV, LV |- *. rewrite EL in NFV, LV |- *.
  apply okW_ext; [exact NFV | apply okW_repD; exact Ow|].
  pose proof (lin3r14_win.sD_NF_bnd _ NFV) as B. rewrite LV in B.
  rewrite Tv_repD. rewrite length_app, repeat_length.
  replace (m - length w + length w)%nat with m by lia.
  assert (M3 : (3 <= m)%nat) by lia. pose proof (p4_lin m M3) as PL. rewrite pow4_S.
  assert (ES : N.of_nat (S P) = 2 * N.of_nat m) by (rewrite c_SP; lia). lia.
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
From L3 Require Import lin3e36_resK.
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
