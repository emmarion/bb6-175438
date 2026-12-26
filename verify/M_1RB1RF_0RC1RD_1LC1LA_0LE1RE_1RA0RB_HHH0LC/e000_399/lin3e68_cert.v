From L3 Require lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3m3_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_jumpc lin3e0_fastphi lin3e15_psi lin3e19_land lin3e19_head lin3e19_can lin3e28_head lin3e31_child lin3e68_rounds.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition pn (x : ps) : nat := match x with pA => 0 | pB => 1 | pBp => 2 | pC => 3 | pD => 4 | pDp => 5 end%nat.
Fixpoint pw_eqb (u v : list ps) : bool :=
  match u, v with [], [] => true | x :: u', y :: v' => Nat.eqb (pn x) (pn y) && pw_eqb u' v' | _, _ => false end.
Lemma pw_eqb_eq u : forall v, pw_eqb u v = true -> u = v.
Proof.
  induction u as [|x u IH]; intros [|y v] H; try discriminate; [reflexivity|].
  cbn [pw_eqb] in H. apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. rewrite (IH _ H2).
  destruct x, y; cbn in H1; try discriminate; reflexivity.
Qed.
Definition isA (x : ps) : bool := match x with pA => true | _ => false end.
Lemma isA_repeat l : forallb isA l = true -> l = repeat pA (length l).
Proof.
  induction l as [|x l IH]; intro H; [reflexivity|]. cbn [forallb] in H. apply andb_prop in H as [H1 H2].
  destruct x; try discriminate. cbn [length repeat]. rewrite <- (IH H2). reflexivity.
Qed.
Definition wyp (Yg : N) (q0 : nat) : list ps := firstn (q0 - 2) (lowW (Yg + 4) q0).
Definition wRw (Yg : N) (q0 : nat) : list ps := rpu 1 (wyp Yg q0 ++ [pB; pB]) ++ [pB].
Definition wQw (Yg : N) (q0 Q : nat) : list ps := repeat pA (Q - S q0) ++ skipn (S q0 - Q) (wRw Yg q0).
Definition B0w (Q : nat) (s : N) : list ps := blkN (S Q) (3 * LpN Q + 1 - s).
Definition krw (Yg : N) (q0 Q : nat) (s : N) : nat := (N.to_nat (valW (wQw Yg q0 Q)) + (1 + N.to_nat s))%nat.
Definition urw (Yg : N) (q0 Q : nat) (s : N) : N :=
  cellsW (B0w Q s) + 3 * N.of_nat (krw Yg q0 Q s) - 1 - cellsW (wQw Yg q0 Q).
Definition wmw (n a1 m : nat) : list ps := blkN m (LpN m - 1 - N.of_nat (n - a1 - 2 - m)).
Definition cMw (n a1 m : nat) : N := N.of_nat (n - a1 - 2 - m) + cellsW (wmw n a1 m).
Definition wz1w (n a1 m : nat) : list ps := fst (fst (rnd (wmw n a1 m ++ [pDp]))).
Definition wfw (n a1 m t2 : nat) : list ps := blkN (S m) (valW (wz1w n a1 m) - N.of_nat a1 - N.of_nat t2).
Definition k2w (a1 t2 : nat) : nat := (a1 + (1 + (1 + t2)))%nat.
Definition uw (n a1 m t2 : nat) : N := cellsW (wfw n a1 m t2) + 3 * N.of_nat (k2w a1 t2) - 5 - cellsW (wmw n a1 m).
Definition Enw (n a1 m t2 : nat) : N := Tv (wfw n a1 m t2) + uw n a1 m t2 + 4.
Definition eww (n a1 m t2 j : nat) : N := (Enw n a1 m t2 + p4 (S j) - p4 (m + 2)) mod p4 (S j).
Definition ebW (P a1 m t2 : nat) : N := 94 * p4 (S P - 1) + Enw (S P) a1 m t2 - p4 (m + 2).
Definition r1W (P a1 : nat) : N := 2 * LpN P + 2 + N.of_nat a1.
Definition certWB (P : nat) (Yg : N) (q0 Q : nat) (s : N) (a1 m t2 k0 j : nat) : bool :=
  let n := S P in
  let v1 := valW (wz1w n a1 m) in
  (Nat.leb 2 P && ((Yg + 4) mod 4 =? 0) && (Yg + 4 <? p4 (S q0)) && Nat.leb 2 q0 && Nat.leb (q0 + 2) n && Nat.leb (Q + 3) n &&
   pw_eqb (lowW (Yg + 4) q0) (wyp Yg q0 ++ [pA; pD]) && forallb isA (firstn (S q0 - Q) (wRw Yg q0)) &&
   okb (wyp Yg q0 ++ [pA; pDp]) &&
   okb (wQw Yg q0 Q) && (s <=? 3 * LpN Q + 1) && (N.of_nat (n - Q) <=? s + LpN Q) && nfb (B0w Q s) &&
   (urw Yg q0 Q s + 3 <=? 6 * N.of_nat n) &&
   Nat.leb 1 a1 && Nat.leb (a1 + 2 + m) n && (N.of_nat (n - a1 - 2 - m) + 1 <=? LpN m) &&
   (2 * N.of_nat a1 + p4 (Q + 2) =? cMw n a1 m + 2 * N.of_nat n + urw Yg q0 Q s + Tv (B0w Q s) + 4) &&
   negb (snd (fst (rnd (wmw n a1 m ++ [pDp])))) &&
   okb (wz1w n a1 m) && nfb (wz1w n a1 m) && Nat.eqb (length (wz1w n a1 m)) (S m) &&
   (N.of_nat a1 + N.of_nat t2 <=? v1) && nfb (wfw n a1 m t2) &&
   (v1 - N.of_nat a1 - N.of_nat t2 + N.of_nat (n - 1 - m) + 1 <=? LpN (S m)) &&
   (uw n a1 m t2 + 3 <=? 6 * N.of_nat (n - 1)) &&
   (Enw n a1 m t2 mod 4 =? 0) && Nat.leb (m + 2) (S j) && Nat.leb (j + 2) n && (Enw n a1 m t2 <? p4 (S j)) &&
   okb (lowW (eww n a1 m t2 j) j) && (Tv (lowW (eww n a1 m t2 j) j) + 4 * N.of_nat n + 15 <=? p4 (S j)) &&
   Nat.leb 1 k0 && Nat.leb k0 j && Nat.leb (2 * k0 + j + 2) n && (8 * N.of_nat n + 7 <=? p4 k0))%bool.
Lemma p4S k : p4 (S k) = 4 * p4 k.
Proof. apply pow4_S. Qed.
Theorem certW_ok P rho gbc Yg q0 Q s a1 m t2 k0 j c Yd : certWB P Yg q0 Q s a1 m t2 k0 j = true ->
  rho <= LpN (S P) - 1 -> 3 <= gbc ->
  (Z.of_N Yg = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8) + 2)%Z ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  exists ct sf inc hf wf, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\
    OSt (2 * P + 3) hf wf sf /\ VZ (2 * P + 3) hf wf = VoutZ P (ebW P a1 m t2).
Proof.
  unfold certWB. cbv zeta. intros H Hr Hg EY Ed EYd.
  apply andb_prop in H as [H Hsz].
  apply andb_prop in H as [H Hk0n].
  apply andb_prop in H as [H Hk0j].
  apply andb_prop in H as [H Hk0].
  apply andb_prop in H as [H Hcrit].
  apply andb_prop in H as [H Hokw].
  apply andb_prop in H as [H HEnJ].
  apply andb_prop in H as [H Hjn].
  apply andb_prop in H as [H Hm2j].
  apply andb_prop in H as [H HEn4].
  apply andb_prop in H as [H Hu].
  apply andb_prop in H as [H Hv1f].
  apply andb_prop in H as [H HNf].
  apply andb_prop in H as [H Hat].
  apply andb_prop in H as [H Hlz].
  apply andb_prop in H as [H HNz].
  apply andb_prop in H as [H Hokz].
  apply andb_prop in H as [H Hcz].
  apply andb_prop in H as [H Hsc].
  apply andb_prop in H as [H Hmx].
  apply andb_prop in H as [H Ha1n].
  apply andb_prop in H as [H Ha1].
  apply andb_prop in H as [H Hur].
  apply andb_prop in H as [H HNB0].
  apply andb_prop in H as [H Has].
  apply andb_prop in H as [H Hs].
  apply andb_prop in H as [H HokQ].
  apply andb_prop in H as [H HokJ].
  apply andb_prop in H as [H HfA].
  apply andb_prop in H as [H Hsplit].
  apply andb_prop in H as [H HQn].
  apply andb_prop in H as [H Hq0n].
  apply andb_prop in H as [H Hq2].
  apply andb_prop in H as [H HYq].
  apply andb_prop in H as [H HY4].
  rename H into HP2.
  apply Nat.leb_le in HP2, Hq2, Hq0n, HQn, Ha1, Ha1n, Hm2j, Hjn, Hk0, Hk0j, Hk0n.
  apply N.eqb_eq in HY4, Hsc, HEn4. apply N.ltb_lt in HYq, HEnJ.
  apply N.leb_le in Hs, Has, Hur, Hmx, Hat, Hv1f, Hu, Hcrit, Hsz.
  apply pw_eqb_eq in Hsplit. apply isA_repeat in HfA. apply okb_ok in HokJ, HokQ, Hokz, Hokw.
  apply nfb_NF in HNB0, HNz, HNf. apply Nat.eqb_eq in Hlz. apply negb_true_iff in Hcz.
  set (n := S P) in *.
  unfold ebW. change (S P) with n.
  unfold eww, Enw, uw, urw, cMw, krw, k2w in *.
  set (wy' := wyp Yg q0) in *. set (wR := wRw Yg q0) in *. set (wQ := wQw Yg q0 Q) in *.
  set (B0 := B0w Q s) in *. set (wm := wmw n a1 m) in *. set (wz1 := wz1w n a1 m) in *. set (wf := wfw n a1 m t2) in *.
  set (kr := (N.to_nat (valW wQ) + (1 + N.to_nat s))%nat) in *.
  set (k2 := (a1 + (1 + (1 + t2)))%nat) in *.
  assert (Lwy : length wy' = (q0 - 2)%nat).
  { pose proof (f_equal (@length ps) Hsplit) as HL. rewrite lowW_length, length_app in HL. cbn [length] in HL. clear - HL. lia. }
  set (d0 := (n - q0)%nat).
  assert (Ew : lowW (Yg + 4) n = (pD :: repeat pD (d0 - 1) ++ wy') ++ [pA; pD]).
  { replace n with (d0 + q0)%nat at 1 by (unfold d0; clear - Hq0n; lia). rewrite (lowW_small _ _ _ HYq), Hsplit.
    replace d0 with (S (d0 - 1)) at 1 by (unfold d0; clear - Hq0n; lia). cbn [repeat app]. rewrite <- app_assoc. reflexivity. }
  set (v' := repeat pD (d0 - 1) ++ wy') in *.
  assert (HNw : NF ((pD :: v') ++ [pA; pD])) by (rewrite <- Ew; apply NF_lowW).
  assert (Hn : NF (pD :: v')) by (apply NF_app in HNw; exact (proj1 HNw)).
  assert (Hlw : length ((pD :: v') ++ [pA; pD]) = n) by (rewrite <- Ew; apply lowW_length).
  assert (Hl : length ((pD :: v') ++ [pA; pDp]) = n) by (rewrite length_app in Hlw |- *; exact Hlw).
  assert (HYn : Yg + 4 < p4 (S n)).
  { assert (Hpp : p4 (S q0) <= p4 (S n)) by (apply N.pow_le_mono_r; clear - Hq0n; lia). clear - Hpp HYq. lia. }
  assert (HTv : Tv ((pD :: v') ++ [pA; pDp]) = Yg + 4).
  { replace ((pD :: v') ++ [pA; pDp]) with (((pD :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
    rewrite (Tv_last0 _ pDp eq_refl), <- app_assoc. cbn [app]. change (pD :: v' ++ [pA; pD]) with ((pD :: v') ++ [pA; pD]).
    rewrite <- Ew.
    destruct (dec_val n (Yg + 4) HY4 ltac:(clear - HYn; lia)) as [_ E].
    unfold hOf in E. rewrite N.div_small in E by assumption. unfold hvO in E. clear - E. lia. }
  assert (Hnf : nfrz ((pD :: v') ++ [pA; pDp]) = 1).
  { replace ((pD :: v') ++ [pA; pDp]) with (((pD :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
    apply nfrz_Dp. apply NF_app. split; [exact Hn | repeat constructor]. }
  assert (HokwJ : okW ((pD :: v') ++ [pA; pDp])).
  { unfold v'. change (pD :: repeat pD (d0 - 1) ++ wy') with (repeat pD (S (d0 - 1)) ++ wy'). rewrite <- app_assoc.
    apply okW_repD_app. exact HokJ. }
  assert (HE : ESt n ((pD :: v') ++ [pA; pDp]) (valW ((pD :: v') ++ [pA; pDp]))).
  { unfold ESt. split; [assumption|]. split.
    - replace ((pD :: v') ++ [pA; pDp]) with (((pD :: v') ++ [pA]) ++ [pDp]) by (rewrite <- app_assoc; reflexivity).
      apply fzl_Dp. apply NF_app. split; [exact Hn | repeat constructor].
    - split; [exact Hl|]. split; [unfold n; clear; lia | reflexivity]. }
  destruct (ESt_facts _ _ _ HE) as (_ & _ & Hpsi). rewrite HTv, Hnf in Hpsi.
  assert (Epsi : (psi (FE n tE) (valW ((pD :: v') ++ [pA; pDp])) = psi (FE n tE) rho - Z.of_N (gbc - 2))%Z).
  { clear - Hpsi EY Hg. unfold n in *. lia. }
  set (a := (n - Q)%nat) in *.
  assert (LwR : length wR = S q0).
  { unfold wR, wRw. change (wyp Yg q0) with wy'. rewrite length_app, rpu_length, length_app, Lwy. cbn [length]. clear - Hq2. lia. }
  assert (ERof : Rof pD v' = repeat pA a ++ wQ).
  { unfold Rof, v'. cbn [plo]. rewrite <- app_assoc, rpu_repD, <- app_assoc.
    change (rpu 1 (wy' ++ [pB; pB]) ++ [pB]) with wR.
    unfold wQ, wQw. change (wRw Yg q0) with wR.
    rewrite <- (firstn_skipn (S q0 - Q) wR) at 1. rewrite HfA, length_firstn, LwR.
    rewrite !app_assoc, <- !repeat_app. f_equal. f_equal. unfold a, d0. clear - Hq0n HQn. lia. }
  assert (LwQ : length wQ = Q).
  { unfold wQ, wQw. change (wRw Yg q0) with wR. rewrite length_app, repeat_length, length_skipn, LwR. clear - HQn. lia. }
  destruct (okW_blk wQ HokQ) as [Hv EwQ]. rewrite LwQ in Hv, EwQ.
  set (v := valW wQ) in *.
  pose proof (LpN_pos Q) as HLQ.
  destruct (settle Q v s Hv Hs) as [ur Eset].
  change (N.to_nat v + (1 + N.to_nat s))%nat with kr in Eset.
  change (blkN (S Q) (3 * LpN Q + 1 - s)) with B0 in Eset.
  rewrite EwQ in Eset.
  pose proof (rndK_app (repeat pA (a - 1)) (NF_repA _) _ _ _ _ Eset) as ER0.
  assert (Ea : repeat pA (a - 1) ++ pA :: wQ = repeat pA a ++ wQ).
  { replace a with (S (a - 1)) at 2 by (unfold a; clear - HQn; lia). cbn [repeat]. rewrite (repeat_cons (a - 1) pA), <- app_assoc. reflexivity. }
  rewrite Ea, <- ERof in ER0.
  set (W0 := repeat pA (a - 1) ++ B0) in *.
  assert (HN0 : NF W0) by (apply NF_app; split; [apply NF_repA | exact HNB0]).
  assert (HrB0 : 3 * LpN Q + 1 - s < LpN (S Q)) by (rewrite LpN_S; clear - HLQ; lia).
  destruct (blk_okW (S Q) _ HrB0 (fzl_NF _ HNB0)) as [HokB0 HvB0].
  change (blkN (S Q) (3 * LpN Q + 1 - s)) with B0 in HokB0, HvB0.
  assert (LB0 : length B0 = S Q) by apply blkN_length.
  assert (Hok0 : okW W0).
  { apply okW_repA; [exact HokB0|]. right. rewrite HvB0, LB0, LpN_S. clear - Hs Has HQn. unfold a in *. lia. }
  assert (Hl0 : length W0 = n) by (unfold W0; rewrite length_app, repeat_length, LB0; unfold a; clear - HQn; lia).
  pose proof (rndK_cells _ _ _ _ ER0) as HC0.
  rewrite ERof in HC0. unfold W0 in HC0. rewrite !cellsW_app, !cells_repA in HC0.
  assert (Eur : N.of_nat ur = cellsW B0 + 3 * N.of_nat kr - 1 - cellsW wQ) by (clear - HC0 HQn; unfold a in *; lia).
  rewrite <- Eur in Hur, Hsc.
  pose proof (LpN_ge P) as HLP.
  assert (Hur3 : N.of_nat ur + 3 <= 6 * LpN P) by (clear - Hur HLP; unfold n in *; lia).
  set (qm := (n - a1 - 2)%nat) in *.
  set (r1 := 2 * LpN P + 2 + N.of_nat a1).
  assert (Hqm : (m <= qm)%nat) by (clear - Ha1n; unfold qm; lia).
  assert (EP : P = (a1 + S qm)%nat) by (clear - Ha1n; unfold qm, n; lia).
  assert (EM : blkN qm (LpN qm - 1) = repeat pA (qm - m) ++ wm).
  { pose proof (maxblk (qm - m) m 0 ltac:(clear - Hmx; lia)) as E. replace (qm - m + m)%nat with qm in E by (clear - Hqm; lia).
    rewrite N.sub_0_r in E. rewrite E. unfold wm, wmw. change (n - a1 - 2)%nat with qm. do 2 f_equal. clear. lia. }
  assert (EX1 : blkN n r1 = pB :: repeat pD a1 ++ pDp :: repeat pA (qm - m) ++ wm).
  { pose proof (blkN_X1 a1 qm) as E. rewrite <- EP in E. unfold n, r1. rewrite E, EM. reflexivity. }
  assert (Hr1 : r1 < LpN n) by (clear - HLP Ha1n; unfold r1, n in *; rewrite LpN_S; lia).
  assert (Hr1' : 1 <= r1) by (unfold r1; clear; lia).
  assert (EvX : (Ev (blkN n r1) = 3 * Z.of_N r1 - Z.of_N (cellsW (blkN n r1)) - 2 * Z.of_nat n)%Z).
  { pose proof (blk_okG n r1 Hr1) as HG. destruct (okG_blk _ HG) as (Hfx & _ & _).
    pose proof (idx3 _ Hfx) as E3. rewrite (idx_blkN n r1 Hr1), blkN_length in E3. clear - E3. lia. }
  assert (CX : cellsW (blkN n r1) = 4 + N.of_nat a1 + (N.of_nat (qm - m) + cellsW wm)).
  { rewrite EX1. cbn [cellsW ccl]. rewrite cellsW_app. cbn [cellsW ccl]. rewrite cellsW_app, cells_repD, cells_repA. clear. lia. }
  assert (TW0 : Tv W0 + p4 (Q + 2) = p4 (S n) + Tv B0).
  { unfold W0. rewrite Tv_app, LB0. pose proof (Tv_repA (a - 1)) as HT.
    assert (E1 : p4 (S n) = p4 (S Q) * p4 (S (a - 1))) by (rewrite <- p4_add; f_equal; unfold a; clear - HQn; lia).
    assert (E2 : p4 (Q + 2) = 4 * p4 (S Q)) by (replace (Q + 2)%nat with (S (S Q)) by (clear; lia); apply p4S).
    rewrite E1, E2, <- HT. ring. }
  pose proof (LpN_q P) as HLq.
  assert (EEv : (Ev (blkN n r1) + Z.of_N (hvO n 0) + Z.of_N (6 * LpN P - N.of_nat ur) =
                 Z.of_N (Tv W0) + Z.of_N (hvO n (N.of_nat (phi_ pD))) + 2)%Z).
  { cbn [phi_ N.of_nat]. rewrite EvX, CX. pose proof (p4S n) as E4.
    clear - Hur3 Hsc TW0 HLq E4. unfold r1, n in *. lia. }
  destruct (rnd (wm ++ [pDp])) as [[wz1' cz] e1] eqn:ERz.
  assert (Ez1 : wz1 = wz1') by (unfold wz1, wz1w; change (wmw n a1 m) with wm; rewrite ERz; reflexivity).
  cbn [fst snd] in Hcz. subst cz. subst wz1'.
  destruct (okW_blk wz1 Hokz) as [Hv1 Ewz1]. rewrite Hlz in Hv1, Ewz1.
  set (v1 := valW wz1) in *.
  assert (Ea1 : a1 = S (a1 - 1)) by (clear - Ha1; lia).
  destruct (rndK_blkN (S m) (a1 - 1) v1 ltac:(clear - Hat; lia) Hv1) as [cA EA].
  rewrite Ewz1 in EA. destruct (rndK_one _ _ _ ERz) as [cB EB].
  destruct (rndK_trans _ _ _ _ _ _ _ EB EA) as [cC EC]. cbn [Nat.add] in EC. rewrite <- Ea1 in EC.
  pose proof (rndK_app (repeat pA (qm - m)) (NF_repA _) _ _ _ _ EC) as EZ1.
  destruct (rnd_blkN_pos (S m) (v1 - N.of_nat (a1 - 1)) ltac:(clear - Hat Ha1; lia) ltac:(clear - Hv1; lia)) as [e2 ER2].
  replace (v1 - N.of_nat (a1 - 1) - 1) with (v1 - N.of_nat a1) in ER2 by (clear - Ha1; lia).
  pose proof (rnd_app_NF (repeat pA (qm - m)) (NF_repA _) _ _ _ ER2) as EZ2.
  destruct (rndK_blkN (S m) t2 (v1 - N.of_nat a1) ltac:(clear - Hat; lia) ltac:(clear - Hv1; lia)) as [cD ED3].
  change (blkN (S m) (v1 - N.of_nat a1 - N.of_nat t2)) with wf in ED3.
  pose proof (rndK_app (repeat pA (qm - m)) (NF_repA _) _ _ _ _ ED3) as EZ3.
  destruct (phase3 a1 t2 _ _ _ _ _ _ _ EZ1 EZ2 EZ3) as [u EU].
  change (a1 + (1 + (1 + t2)))%nat with k2 in EU.
  assert (EX1d : blkN n r1 ++ [pDp] = pB :: repeat pD a1 ++ pDp :: repeat pA (qm - m) ++ wm ++ [pDp]).
  { rewrite EX1. cbn [app]. rewrite <- app_assoc. cbn [app]. rewrite <- app_assoc. reflexivity. }
  rewrite <- EX1d in EU.
  set (W1 := pC :: pA :: repeat pA a1 ++ repeat pA (qm - m) ++ wf) in *.
  assert (LWf : length wf = S m) by apply blkN_length.
  assert (EW1 : W1 = pC :: repeat pA (n - 1 - m) ++ wf).
  { unfold W1. f_equal. change (pA :: repeat pA a1 ++ repeat pA (qm - m) ++ wf) with (repeat pA (S a1) ++ repeat pA (qm - m) ++ wf).
    rewrite app_assoc, <- repeat_app. f_equal. f_equal. clear - Ha1n. unfold qm. lia. }
  assert (HN1 : NF W1).
  { rewrite EW1. constructor; [reflexivity|]. apply NF_app. split; [apply NF_repA | exact HNf]. }
  assert (Hrf : v1 - N.of_nat a1 - N.of_nat t2 < LpN (S m)) by (clear - Hv1; lia).
  destruct (blk_okW (S m) _ Hrf (fzl_NF _ HNf)) as [Hokf Hvf].
  change (blkN (S m) (v1 - N.of_nat a1 - N.of_nat t2)) with wf in Hokf, Hvf.
  assert (Hok1 : okW W1).
  { rewrite EW1. cbn [okW]. split; [|exact I]. apply okW_repA; [exact Hokf|]. right. rewrite Hvf, LWf. exact Hv1f. }
  assert (Hl1 : length W1 = S n).
  { rewrite EW1. cbn [length]. rewrite length_app, repeat_length, LWf. clear - Ha1n. lia. }
  pose proof (rndK_cells _ _ _ _ EU) as HC1.
  rewrite cellsW_app, CX in HC1. rewrite EW1 in HC1. cbn [cellsW ccl] in HC1. rewrite cellsW_app, cells_repA in HC1.
  assert (Eu : N.of_nat u = cellsW wf + 3 * N.of_nat k2 - 5 - cellsW wm) by (clear - HC1 Ha1n; unfold qm in *; lia).
  rewrite <- Eu in *.
  pose proof (LpN_ge (n - 2)) as HLn2.
  assert (Hu3 : N.of_nat u + 3 <= 6 * LpN (n - 2)) by (clear - Hu HLn2 HP2; unfold n in *; lia).
  set (X := p4 (n - 1)).
  assert (EX16 : p4 (S n) = 16 * X).
  { unfold X. replace (S n) with (S (S (n - 1))) by (clear; unfold n; lia). rewrite !p4S. clear. lia. }
  assert (EX64 : p4 (S (S n)) = 64 * X) by (rewrite p4S, EX16; clear; lia).
  assert (EL2 : 3 * LpN (n - 2) + 1 = X) by (unfold X; rewrite (LpN_q (n - 2)); f_equal; clear - HP2; unfold n; lia).
  set (PJ := p4 (S j)) in *.
  set (R := p4 (n - 1 - S j)).
  assert (EXJ : X = PJ * R) by (unfold X, PJ, R; rewrite <- p4_add; f_equal; clear - Hjn; lia).
  pose proof (p4_pos (n - 1 - S j)) as HRpos. change (1 <= R) in HRpos.
  set (M2 := p4 (m + 2)) in *.
  assert (HM2 : M2 <= PJ) by (unfold M2, PJ; apply N.pow_le_mono_r; clear - Hm2j; lia).
  assert (HPJX : PJ <= X) by (rewrite EXJ; clear - HRpos; nia).
  assert (EM2 : M2 = 4 * p4 (S m)).
  { unfold M2. replace (m + 2)%nat with (S (S m)) by (clear; lia). apply p4S. }
  set (En := Tv wf + N.of_nat u + 4) in *.
  set (eb := 94 * X + En - M2).
  assert (TW1 : Tv W1 + M2 = 32 * X + Tv wf).
  { rewrite EW1. cbn [Tv tdg]. rewrite length_app, repeat_length, LWf, Tv_app, LWf.
    replace (S (n - 1 - m + S m)) with (S n) by (clear - Ha1n; lia).
    pose proof (Tv_repA (n - 1 - m)) as HT.
    assert (E1 : p4 (S n) = p4 (S m) * p4 (S (n - 1 - m))) by (rewrite <- p4_add; f_equal; clear - Ha1n; lia).
    assert (E3 : p4 (S m) * Tv (repeat pA (n - 1 - m)) + 4 * p4 (S m) = 16 * X) by (rewrite <- EX16, E1, <- HT; ring).
    rewrite EM2, EX16. clear - E3. lia. }
  assert (Eeb : eb + (6 * LpN (n - 2) - N.of_nat u) = Tv W1 + hvO (S n) 0 + 2).
  { unfold hvO. rewrite N.sub_0_r, N.mul_1_l, EX64. clear - TW1 EL2 Hu3 HM2 HPJX. unfold eb, En in *. lia. }
  assert (Hb4 : eb mod 4 = 0).
  { pose proof (N.div_mod En 4 ltac:(clear; lia)) as E1. rewrite HEn4, N.add_0_r in E1.
    assert (E2 : X = 4 * p4 (n - 1 - 1)) by (unfold X; rewrite <- p4S; f_equal; clear - HP2; unfold n; lia).
    replace eb with ((94 * p4 (n - 1 - 1) + En / 4 - p4 (S m)) * 4).
    - apply N.Div0.mod_mul.
    - unfold eb. clear - E1 E2 EM2. lia. }
  assert (Hblo : p4 (n - 1) <= eb) by (change (X <= eb); clear - HM2 HPJX; unfold eb; lia).
  assert (Hbhi : eb < 2 * p4 (S (S n))) by (rewrite EX64; clear - HEnJ HPJX; unfold eb; lia).
  assert (Elow : lowW eb j = lowW ((En + PJ - M2) mod PJ) j).
  { rewrite (lowW_mod eb j), (lowW_mod ((En + PJ - M2) mod PJ) j). f_equal.
    change (4 ^ N.of_nat (S j)) with PJ. rewrite N.Div0.mod_mod.
    assert (E5 : (94 * R - 1) * PJ + PJ = 94 * (PJ * R)).
    { set (k := 94 * R - 1). assert (Ek : 94 * R = k + 1) by (unfold k; clear - HRpos; lia).
      rewrite (N.mul_comm PJ R), N.mul_assoc, Ek. ring. }
    replace eb with (En + PJ - M2 + (94 * R - 1) * PJ) by (unfold eb; rewrite EXJ; set (K := (94 * R - 1) * PJ) in *; set (Y := PJ * R) in *; clearbody K Y; clear - E5 HM2; lia).
    apply N.Div0.mod_add. }
  rewrite <- Elow in Hokw, Hcrit.
  exact (cert_F2 P rho gbc c Yd pD v' kr ur W0 k0 j 0 r1 k2 W1 u eb HP2 Hr Hg Ed EYd Hn HokwJ Hl Epsi ER0 HN0 Hok0 Hl0 Hur3
           Hk0 Hk0j Hk0n Hsz (or_introl eq_refl) Hr1' Hr1 EEv EU HN1 Hok1 Hl1 Hu3 Eeb Hb4 Hblo Hbhi Hokw Hcrit).
Qed.
