From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3r13_psi lin3s7_blk lin3s7_cells lin3r20_round lin3r20_jumpc lin3e15_psi lin3e17_word lin3e19_land.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma rts_eqb_refl X : rts_eqb X X = true.
Proof. induction X as [|x X IH]; [reflexivity|]. cbn [rts_eqb]. rewrite IH. destruct x; reflexivity. Qed.
Lemma snoc_word (h : nat) w : enc (2 :: h :: dg w ++ [0])%nat ++ dgt 2 ++ [T0] = enc (2 :: h :: dg (w ++ [pDp]) ++ [0])%nat.
Proof.
  rewrite dg_app. cbn [dg pdig app].
  change (2 :: h :: dg w ++ [0])%nat with (([2; h] ++ dg w) ++ [0])%nat.
  change (2 :: h :: (dg w ++ [0; 2]) ++ [0])%nat with ([2; h] ++ (dg w ++ [0; 2]) ++ [0])%nat.
  rewrite !enc_app, <- !app_assoc. reflexivity.
Qed.
Lemma valW_pos1 x v : nfz x = true -> 1 <= valW (x :: v).
Proof. intro Hx. cbn [valW]. destruct x; cbn in Hx; try discriminate; cbn [offp]; lia. Qed.
Lemma OSt_NF P h w : NF w -> okW w -> length w = P -> (1 <= P)%nat -> (h = 0 \/ h = 1) -> OSt P h w (valW w + offO P h).
Proof.
  intros Hn Hok Hl HP Hh. unfold OSt. repeat split; try assumption; [apply fzl_NF; exact Hn|].
  destruct w as [|x w]; [cbn in Hl; lia|]. inversion Hn; subst. apply valW_pos1. assumption.
Qed.
Lemma OSt_snoc P h w : NF w -> okW w -> length w = P -> (1 <= P)%nat -> (h = 0 \/ h = 1) ->
  OSt (S P) h (w ++ [pDp]) (valW (w ++ [pDp]) + offO (S P) h).
Proof.
  intros Hn Hok Hl HP Hh. unfold OSt. split; [exact Hh|]. split; [apply snoc_ok; auto|].
  split; [apply fzl_Dp; exact Hn|]. split; [rewrite length_app; cbn; lia|]. split; [lia|]. split; [|reflexivity].
  destruct w as [|x w]; [cbn in Hl; lia|]. inversion Hn; subst. cbn [app]. apply valW_pos1. assumption.
Qed.
Theorem stepb_ex P s h wb G H h' w' : OSt P h wb s -> NF w' -> okW w' -> length w' = P -> (h' = 0 \/ h' = 1) -> 3 <= G ->
  Tv w' + hvO P h' + G + 4 * nfrz wb = Tv wb + hvO P h + 2 ->
  let s' := valW w' + offO P h' in let s2 := valW (w' ++ [pDp]) + offO (S P) h' in
  stepb P s G H (s - s', 2%nat, 0%nat, S P, s2) = Some H /\ OSt (S P) h' (w' ++ [pDp]) s2.
Proof.
  intros HS Hn Hok Hl Hh HG E. cbv zeta.
  destruct (OSt_facts _ _ _ _ HS) as (Hs & Hs1 & _ & _ & _ & _ & Hpsi).
  assert (HP : (1 <= P)%nat) by (destruct HS as (_ & _ & _ & _ & HP & _); exact HP).
  pose proof (OSt_NF P h' w' Hn Hok Hl HP Hh) as HS'.
  destruct (OSt_facts _ _ _ _ HS') as (Hs' & _ & _ & _ & _ & Hphi' & Hpsi').
  rewrite (nfrz_NF w' Hn) in Hpsi'.
  assert (Epsi : (psi (FO P tE) (valW w' + offO P h') = psi (FO P tE) s - Z.of_N (G - 2))%Z).
  { lia. }
  assert (HG2 : 1 <= G - 2) by lia.
  destruct (OSt_land P s h' w' _ (G - 2) Hs HS' HG2 Epsi) as [Hle Hu].
  pose proof (OSt_snoc P h' w' Hn Hok Hl HP Hh) as HS2.
  destruct (OSt_facts _ _ _ _ HS2) as (Hs2 & _ & _ & _ & _ & Hphi2 & _).
  split; [|exact HS2].
  set (s' := valW w' + offO P h') in *. set (s2 := valW (w' ++ [pDp]) + offO (S P) h') in *.
  unfold stepb.
  assert (B1 : ((s - s' <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s (s - s') + N.of_nat 2 =? G))%bool = true).
  { rewrite Hu. apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply N.leb_le | apply N.leb_le | apply N.eqb_eq]; lia. }
  rewrite B1. cbn [iterC]. replace (s - (s - s')) with s' by lia.
  rewrite Hphi', snoc_word, <- Hphi2, rts_eqb_refl. cbn [andb].
  assert (B2 : (s2 <=? 2 * LpN (S P)) = true) by (apply N.leb_le; exact Hs2).
  rewrite B2. cbn [N.of_nat]. replace (0 <=? H) with true by (symmetry; apply N.leb_le; lia).
  cbn [andb]. rewrite N.sub_0_r. reflexivity.
Qed.
Lemma offp_rel x l l' c : nfz x = true -> 1 <= c -> 3 * l' + 1 = c * (3 * l + 1) -> offp x l' <= c * offp x l.
Proof. intros Hx Hc E. destruct x; cbn in Hx; try discriminate; cbn [offp]; nia. Qed.
Lemma xfer_len c u : forall v v' : list ps, 3 * LpN (length v') + 1 = c * (3 * LpN (length v) + 1) ->
  3 * LpN (length (u ++ v')) + 1 = c * (3 * LpN (length (u ++ v)) + 1).
Proof.
  induction u as [|x u IH]; intros v v' E; [exact E|]. cbn [app length]. rewrite !LpN_S.
  pose proof (IH v v' E). lia.
Qed.
Lemma valW_xfer c u : NF u -> forall v v', 1 <= c -> 3 * LpN (length v') + 1 = c * (3 * LpN (length v) + 1) ->
  valW v' <= c * valW v -> valW (u ++ v') <= c * valW (u ++ v).
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v v' Hc E Hv; [exact Hv|]. cbn [app valW].
  pose proof (IH v v' Hc E Hv). pose proof (offp_rel x _ _ c Hx Hc (xfer_len c u v v' E)). lia.
Qed.
Theorem okW_xfer c u : NF u -> forall v v', 1 <= c -> 3 * LpN (length v') + 1 = c * (3 * LpN (length v) + 1) ->
  valW v' <= c * valW v -> okW (u ++ v) -> okW v' -> okW (u ++ v').
Proof.
  induction 1 as [|x u Hx Hu IH]; intros v v' Hc E Hv Hok Hok'; [exact Hok'|]. cbn [app okW] in *.
  destruct Hok as [Hok1 Hok2]. split; [exact (IH v v' Hc E Hv Hok1 Hok')|].
  destruct x; cbn in Hx; try discriminate; try exact I.
  pose proof (valW_xfer c u Hu v v' Hc E Hv). pose proof (xfer_len c u v v' E). nia.
Qed.
Lemma okW_final u : NF u -> okW (u ++ [pB; pD; pDp]) -> okW (u ++ [pC; pA; pC; pA; pDp]).
Proof.
  intros Hu Hok. apply (okW_xfer 16 u Hu [pB; pD; pDp]); [lia|reflexivity|vm_compute; discriminate|exact Hok|].
  cbn. repeat split; lia.
Qed.
Lemma dead_word (h : nat) u :
  enc (2 :: h :: dg (u ++ [pB; pDp; pB]) ++ [0])%nat ++ dgt 2 ++ [T0; T1; T0] =
  enc ((2 :: [h]) ++ dg (u ++ [pB; pDp; pB; pDp; pD]) ++ [0])%nat.
Proof.
  rewrite !dg_app. cbn [dg pdig app].
  change (2 :: h :: (dg u ++ [1; 1; 0; 2; 1; 1]) ++ [0])%nat with ([2; h] ++ (dg u ++ [1; 1; 0; 2; 1; 1]) ++ [0])%nat.
  change (2 :: h :: (dg u ++ [1; 1; 0; 2; 1; 1; 0; 2; 0; 1]) ++ [0])%nat
    with ([2; h] ++ (dg u ++ [1; 1; 0; 2; 1; 1; 0; 2; 0; 1]) ++ [0])%nat.
  rewrite !enc_app, <- !app_assoc. reflexivity.
Qed.
Theorem finalb_ex P s h u : OSt P h (u ++ [pB; pD; pDp]) s -> NF u ->
  let sf := valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h in
  finalb P s 6 (1, 2%nat, 3%nat, S (S P), sf) = Some (S (S P), sf, 4%nat) /\
  OSt (S (S P)) h (u ++ [pC; pA; pC; pA; pDp]) sf.
Proof.
  intros HS Hu. cbv zeta.
  destruct (OSt_facts _ _ _ _ HS) as (Hs & Hs1 & Hhd & Hrr & Hblk & _ & _).
  destruct HS as (Hh & Hok & Hf & Hl & HP & Hv1 & Es).
  set (wb := u ++ [pB; pD; pDp]) in *. set (rr := valW wb) in *.
  assert (HF : famOK (FO P tE)) by (left; reflexivity).
  destruct (okW_blk wb Hok) as [Hlt _]. rewrite Hl in Hlt. fold rr in Hlt.
  assert (Hr2 : 2 <= rr).
  { unfold rr, wb. pose proof (valW_app_ge u [pB; pD; pDp]). cbn [valW offp length] in *. cbn [LpN] in *. lia. }
  assert (Hs1' : rrF (FO P tE) (s - 1) = rr - 1 /\ hdF (FO P tE) (s - 1) = h).
  { rewrite Es. unfold rrF, hdF, offO, offR. cbn [isOdd levF]. pose proof (LpN_pos P).
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    - destruct (N.eqb_spec (rr + (LpN P + 1) - 1) 0); [lia|].
      destruct (N.leb_spec (rr + (LpN P + 1) - 1) (LpN P)); [lia|]. split; lia.
    - destruct (N.eqb_spec (rr + 1 - 1) 0); [lia|]. destruct (N.leb_spec (rr + 1 - 1) (LpN P)); [|lia]. split; lia. }
  destruct Hs1' as [Hr1 Hh1].
  assert (U4 : usedFN (FO P tE) s 1 = 4).
  { apply (used_one_4 (FO P tE) s HF Hs); cbn [levF]; rewrite ?Hrr, ?Hblk; try lia; try assumption.
    unfold wb. change (u ++ [pB; pD; pDp]) with (u ++ [pB; pD] ++ [pDp]). rewrite app_assoc, lastP_app. discriminate. }
  assert (Hb1 : blkN P (rr - 1) = u ++ [pB; pDp; pB]).
  { pose proof (blkN_eq P (N.to_nat rr)) as B0. rewrite N2Nat.id, Hblk in B0.
    destruct (rnd_blk P (N.to_nat rr) ltac:(rewrite <- (Nat2N.id (Lp P)), <- LpN_eq; lia)) as [e R].
    rewrite <- B0 in R. unfold wb in R.
    assert (R' : rnd (u ++ [pB; pD; pDp]) = (u ++ [pB; pDp; pB], false, true)).
    { unfold rnd. apply (rndc_NF_nc u Hu). reflexivity. }
    rewrite R' in R. injection R as R _ _.
    pose proof (blkN_eq P (predw P (N.to_nat rr))) as B1. rewrite <- R in B1.
    unfold predw in B1. destruct (Nat.eqb_spec (N.to_nat rr) 0) as [E0|_]; [lia|].
    replace (N.of_nat (N.to_nat rr - 1)) with (rr - 1) in B1 by lia. exact B1. }
  assert (Hphi1 : phiON P (s - 1) = (2 :: N.to_nat h :: dg (u ++ [pB; pDp; pB]) ++ [0])%nat).
  { rewrite Es. unfold phiON, offO, offR. cbn [isOdd levF]. rewrite !blkFast_eq. pose proof (LpN_pos P).
    destruct Hh as [-> | ->]; cbn [N.eqb Pos.eqb].
    - destruct (N.eqb_spec (rr + (LpN P + 1) - 1) 0); [lia|].
      destruct (N.leb_spec (rr + (LpN P + 1) - 1) (LpN P)); [lia|].
      replace (rr + (LpN P + 1) - 1 - LpN P - 1) with (rr - 1) by lia. rewrite Hb1. reflexivity.
    - destruct (N.eqb_spec (rr + 1 - 1) 0); [lia|]. destruct (N.leb_spec (rr + 1 - 1) (LpN P)); [|lia].
      replace (rr + 1 - 1 - 1) with (rr - 1) by lia. rewrite Hb1. reflexivity. }
  assert (Hu' : NF (u ++ [pC; pA; pC; pA])) by (apply NF_app; split; [exact Hu | repeat constructor]).
  assert (HSf : OSt (S (S P)) h (u ++ [pC; pA; pC; pA; pDp]) (valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h)).
  { unfold OSt. split; [exact Hh|]. split; [apply okW_final; assumption|].
    split; [change (u ++ [pC; pA; pC; pA; pDp]) with (u ++ [pC; pA; pC; pA] ++ [pDp]); rewrite app_assoc; apply fzl_Dp; exact Hu'|].
    split; [unfold wb in Hl; rewrite length_app in *; cbn [length] in *; lia|]. split; [lia|]. split; [|reflexivity].
    pose proof (valW_app_ge u [pC; pA; pC; pA; pDp]). cbn [valW offp length] in *. cbn [LpN] in *. lia. }
  split; [|exact HSf].
  destruct (OSt_facts _ _ _ _ HSf) as (_ & _ & _ & _ & _ & Hphif & _).
  set (sf := valW (u ++ [pC; pA; pC; pA; pDp]) + offO (S (S P)) h) in *.
  unfold finalb.
  assert (B1 : ((1 <=? s) && (s <=? 2 * LpN P) && (usedFN (FO P tE) s 1 + N.of_nat 2 =? 6))%bool = true).
  { rewrite U4. apply andb_true_intro; split; [apply andb_true_intro; split|]; [apply N.leb_le | apply N.leb_le | reflexivity]; lia. }
  rewrite B1, Hphi1, dead_word.
  assert (HH : Forall (fun x => (x <= 1)%nat) [N.to_nat h]) by (constructor; [destruct Hh as [-> | ->]; cbn; lia | constructor]).
  assert (R1 : rnd (u ++ [pB; pDp; pB; pDp; pD]) = (u ++ [pBp; pA; pBp; pA; pDp], false, true))
    by (unfold rnd; apply (rndc_NF_nc u Hu); reflexivity).
  assert (R2 : rnd (u ++ [pBp; pA; pBp; pA; pDp]) = (u ++ [pC; pA; pBp; pA; pDp], false, false))
    by (unfold rnd; apply (rndc_NF_nc u Hu); reflexivity).
  assert (R3 : rnd (u ++ [pC; pA; pBp; pA; pDp]) = (u ++ [pC; pA; pC; pA; pDp], false, false))
    by (unfold rnd; apply (rndc_NF_nc u Hu); reflexivity).
  pose proof (fun w => bridge [N.to_nat h] w t1 HH (or_intror eq_refl)) as Br.
  cbn [app] in Br |- *. cbn [iterC].
  rewrite (Br (u ++ [pB; pDp; pB; pDp; pD])), R1. cbn [addLast app].
  rewrite (Br (u ++ [pBp; pA; pBp; pA; pDp])), R2. cbn [addLast app].
  rewrite (Br (u ++ [pC; pA; pBp; pA; pDp])), R3. cbn [addLast app].
  rewrite Hphif, rts_eqb_refl. reflexivity.
Qed.
