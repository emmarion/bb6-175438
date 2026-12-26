From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3m3_child lin3s5_child lin3s7_blk lin3s7_cells lin3s7_child.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition decz (x : ps) : ps := match x with pC => pD | pA => pB | y => y end.
Theorem bor2_val u z c x v b : (z = pC \/ z = pA) -> (x = pD \/ x = pC) -> (b = pDp \/ b = pD) ->
  valW (u ++ decz z :: repeat pA c ++ incc x :: v ++ [inc b]) + 2 * LpN (S (length v))
  = valW (u ++ z :: repeat pD c ++ x :: v ++ [b]) + 1.
Proof.
  intros Hz Hx Hb.
  set (Y := x :: v ++ [b]). set (Z := incc x :: v ++ [inc b]).
  assert (HL : length Y = length Z) by (unfold Y, Z; cbn; rewrite !length_app; reflexivity).
  assert (HlZ : length Z = S (S (length v))) by (unfold Z; cbn; rewrite length_app; cbn; lia).
  assert (EZ : valW Z = valW Y + 2 * LpN (S (length v)) + 2).
  { unfold Y, Z. cbn [valW]. rewrite !length_app. cbn [length]. rewrite Nat.add_1_r.
    pose proof (val_last v b (inc b)) as E3.
    destruct Hb as [->| ->]; destruct Hx as [->| ->]; cbn [inc incc offp] in E3 |- *; lia. }
  assert (Hl1 : length (decz z :: repeat pA c ++ Z) = length (z :: repeat pD c ++ Y))
    by (cbn; rewrite !length_app, !repeat_length, HL; reflexivity).
  pose proof (val_mid u _ _ Hl1) as E.
  pose proof (val_rep c Y Z HL) as ER.
  assert (E2 : valW (decz z :: repeat pA c ++ Z) + 2 * LpN (S (length v)) = valW (z :: repeat pD c ++ Y) + 1).
  { cbn [valW]. rewrite !length_app, !repeat_length, HL, HlZ. rewrite HlZ in ER.
    pose proof (LpN_S (S (length v))).
    destruct Hz as [-> | ->]; cbn [decz offp]; lia. }
  lia.
Qed.
Lemma bor2_NF u z c x v b : NF (u ++ z :: repeat pD c ++ x :: v) -> (z = pC \/ z = pA) -> (x = pD \/ x = pC) ->
  (b = pDp \/ b = pD) -> NF (u ++ decz z :: repeat pA c ++ incc x :: v ++ [inc b]).
Proof.
  intros H Hz Hx Hb. apply NF_app in H as [Hu H]. inversion H as [|? ? _ H2]; subst.
  apply NF_app in H2 as [_ H3]. inversion H3 as [|? ? _ Hv]; subst.
  apply NF_app. split; [exact Hu|]. constructor; [destruct Hz as [-> | ->]; reflexivity|]. apply NF_app. split.
  - unfold NF. apply Forall_forall. intros y Hy. apply repeat_spec in Hy. subst. reflexivity.
  - constructor; [destruct Hx as [-> | ->]; reflexivity|]. apply NF_app. split; [exact Hv|].
    constructor; [|constructor]. destruct Hb as [-> | ->]; reflexivity.
Qed.
Lemma bor2_sD u z c x v b : (z = pC \/ z = pA) -> (x = pD \/ x = pC) ->
  sD (u ++ decz z :: repeat pA c ++ incc x :: v ++ [inc b]) + dlt b
  = sD (u ++ z :: repeat pD c ++ x :: v ++ [b]) + dlt (inc b) + 2.
Proof.
  intros Hz Hx. rewrite !sD_app. cbn [sD]. rewrite !sD_app. cbn [sD]. rewrite !sD_app. cbn [sD].
  rewrite !sD_rep. destruct Hz as [-> | ->]; destruct Hx as [-> | ->]; cbn [decz incc dlt]; lia.
Qed.
Lemma bor2_cellsW u z c x v b : (z = pC \/ z = pA) -> (x = pD \/ x = pC) -> (b = pDp \/ b = pD) ->
  cellsW (u ++ decz z :: repeat pA c ++ incc x :: v ++ [inc b]) = cellsW (u ++ z :: repeat pD c ++ x :: v ++ [b]) + 1.
Proof.
  intros Hz Hx Hb. rewrite !cellsW_app. cbn [cellsW]. rewrite !cellsW_app. cbn [cellsW]. rewrite !cellsW_app.
  cbn [cellsW]. rewrite !cellsW_rep.
  destruct Hz as [-> | ->]; destruct Hx as [-> | ->]; destruct Hb as [-> | ->]; cbn [decz incc inc ccl]; lia.
Qed.
Fixpoint borrowZ (T Q : N) (fuel : nat) : option nat :=
  match fuel with
  | O => None
  | S f => let d := (T / Q) mod 4 in
           if d =? 0 then option_map S (borrowZ T (4 * Q) f) else if (d =? 1) || (d =? 3) then Some O else None
  end.
Lemma borrowZ_spec T fuel : forall n c, borrowZ T (4 ^ N.of_nat n) fuel = Some c ->
  ((T / 4 ^ N.of_nat (c + n)) mod 4 = 1 \/ (T / 4 ^ N.of_nat (c + n)) mod 4 = 3) /\
  (forall k, (k < c)%nat -> (T / 4 ^ N.of_nat (k + n)) mod 4 = 0).
Proof.
  induction fuel as [|f IH]; intros n c H; cbn [borrowZ] in H; [discriminate|].
  destruct (N.eqb_spec ((T / 4 ^ N.of_nat n) mod 4) 0) as [E0|E0].
  - destruct (borrowZ T (4 * 4 ^ N.of_nat n) f) as [c'|] eqn:Ec; [|discriminate]. cbn in H. injection H as <-.
    rewrite <- pow4_S in Ec. destruct (IH _ _ Ec) as [H1 H2]. split.
    + replace (S c' + n)%nat with (c' + S n)%nat by lia. exact H1.
    + intros [|k] Hk; [exact E0|]. replace (S k + n)%nat with (k + S n)%nat by lia. apply H2. lia.
  - destruct ((((T / 4 ^ N.of_nat n) mod 4) =? 1) || (((T / 4 ^ N.of_nat n) mod 4) =? 3))%bool eqn:E13;
      [|discriminate].
    injection H as <-. split; [|intros k Hk; lia].
    apply orb_prop in E13 as [E|E]; apply N.eqb_eq in E; auto.
Qed.
Lemma pairOf_13 t : t = 1 \/ t = 3 -> pairOf t = pC \/ pairOf t = pA.
Proof. intros [-> | ->]; cbn; auto. Qed.
Lemma jump_coreZ P rho D b j Lj c fuel : InvB P rho D b -> Lj = LpN (S j) ->
  ((3 * rho - D) / (3 * Lj + 1)) mod 4 <= 1 ->
  borrowZ (3 * rho - D) (4 * (3 * Lj + 1)) fuel = Some c ->
  exists W W', okW W /\ length W = P /\ valW W = rho /\ NF W' /\ length W' = P /\
    valW W' + 2 * Lj = rho + 1 /\ sD W' = Dnext b D + 3 /\ cellsW W' = cellsW W + 1.
Proof.
  intros (w & Hok & Hnf & Hlen & Hval & HsD & Hb) EL Ht1 Ebc.
  set (W := w ++ [b]) in *.
  assert (HlW : length W = P) by (unfold W; rewrite length_app; cbn; lia).
  pose proof (T_rel W) as ET. rewrite Hval, HsD in ET.
  pose proof (lin3e0_fastphi.LpN_q (S j)) as EQ. rewrite <- EL in EQ.
  replace (3 * rho - D) with (Tv W) in Ht1, Ebc by lia. rewrite EQ in Ht1, Ebc.
  assert (Htb : tdg b = 0) by (destruct Hb as [-> | ->]; reflexivity).
  set (t := (Tv W / 4 ^ N.of_nat (S (S j))) mod 4) in Ht1.
  rewrite <- pow4_S in Ebc. destruct (borrowZ_spec _ _ _ _ Ebc) as [H2 H0].
  set (p := S (S j)) in *.
  assert (Hh : (S (c + p) <= S (length w))%nat).
  { destruct (Nat.le_gt_cases (S (c + p)) (S (length w))) as [|Hc]; [assumption|].
    rewrite Tv_digit_high in H2 by (unfold W; rewrite length_app; cbn; lia). destruct H2; discriminate. }
  destruct (lowW_split w b (S (c + p)) Hnf Htb Hh) as [u Eu]. fold W in Eu.
  set (dz := (Tv W / 4 ^ N.of_nat (c + S p)) mod 4) in H2.
  assert (Elz : lowW (Tv W) (S (c + p)) = pairOf dz :: repeat pD c ++ lowW (Tv W) p).
  { cbn [lowW]. replace (S (c + p)) with (c + S p)%nat by lia. fold dz. f_equal.
    apply lowW_zeros. intros k Hk. replace (S (k + p)) with (k + S p)%nat by lia. apply H0. exact Hk. }
  rewrite Elz in Eu.
  set (z := pairOf dz) in Eu.
  assert (Hz : z = pC \/ z = pA) by (apply pairOf_13; exact H2).
  unfold p in Eu.
  rewrite (lowW_S (Tv W) (S j)) in Eu. fold t in Eu.
  set (x := pairOf t) in Eu.
  assert (Hx : x = pD \/ x = pC) by (unfold x, pairOf; destruct (N.eqb_spec t 0); [auto|];
                                          destruct (N.eqb_spec t 1); [auto | lia]).
  pose proof (lowW_length (Tv W) (S j)) as Hl.
  destruct (exists_last (l := lowW (Tv W) (S j)) ltac:(intro E; rewrite E in Hl; discriminate)) as (v & y & Ev).
  rewrite Ev in Eu, Hl. rewrite length_app in Hl. cbn [length] in Hl.
  assert (Hvj : length v = j) by lia.
  assert (Eu' : w ++ [pD] = (u ++ z :: repeat pD c ++ x :: v) ++ [y]).
  { rewrite Eu. rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. }
  apply app_inj_tail in Eu' as [Ew _].
  assert (EW2 : W = u ++ z :: repeat pD c ++ x :: v ++ [b])
    by (unfold W; rewrite Ew, <- !app_assoc; cbn [app]; rewrite <- !app_assoc; reflexivity).
  exists W, (u ++ decz z :: repeat pA c ++ incc x :: v ++ [inc b]). repeat split; try assumption.
  - apply bor2_NF; [rewrite <- Ew; exact Hnf | exact Hz | exact Hx | exact Hb].
  - rewrite <- HlW, EW2. rewrite !length_app. cbn [length]. rewrite !length_app, !repeat_length. cbn [length].
    rewrite !length_app. reflexivity.
  - rewrite <- Hval, EW2, EL, <- Hvj. apply bor2_val; assumption.
  - pose proof (sD_suffix w [b]) as Hsb. fold W in Hsb. rewrite HsD in Hsb.
    pose proof (bor2_sD u z c x v b Hz Hx) as Es. rewrite <- EW2, HsD in Es.
    destruct Hb as [-> | ->]; cbn [Dnext inc dlt sD] in Es, Hsb |- *; lia.
  - rewrite EW2. apply bor2_cellsW; assumption.
Qed.
Definition patOK8 (T Q : N) (fuel : nat) : bool :=
  let t := ((T / Q) mod 4)%N in
  if ((t =? 2) || (t =? 3))%N%bool then true
  else if (t <=? 1)%N then match borrowC T (4 * Q) fuel with Some _ => true | None => false end
  else false.
Lemma jump_core8 P rho D b j Lj fuel : InvB P rho D b -> Lj = LpN (S j) -> patOK8 (3 * rho - D)%N (3 * Lj + 1)%N fuel = true ->
  exists W W', okW W /\ length W = P /\ valW W = rho /\ NF W' /\ length W' = P /\ (valW W' + 2 * Lj = rho)%N /\
    sD W' = Dnext b D /\ (cellsW W' + 2 = cellsW W)%N.
Proof.
  intros (w & Hok & Hnf & Hlen & Hval & HsD & Hb) EL Hp.
  set (W := w ++ [b]) in *.
  assert (HlW : length W = P) by (unfold W; rewrite length_app; cbn; lia).
  pose proof (T_rel W) as ET. rewrite Hval, HsD in ET.
  pose proof (lin3e0_fastphi.LpN_q (S j)) as EQ. rewrite <- EL in EQ.
  replace (3 * rho - D)%N with (Tv W) in Hp by lia. rewrite EQ in Hp.
  assert (Htb : tdg b = 0%N) by (destruct Hb as [-> | ->]; reflexivity).
  unfold patOK8 in Hp.
  set (t := ((Tv W / 4 ^ N.of_nat (S (S j))) mod 4)%N) in Hp.
  destruct ((t =? 2)%N || (t =? 3)%N)%bool eqn:Ht.
  -
    assert (Ht23 : t = 2%N \/ t = 3%N) by (apply orb_prop in Ht as [Ht|Ht]; apply N.eqb_eq in Ht; auto).
    destruct (Nat.lt_ge_cases (S j) (length W)) as [Hj|Hj].
    2: { unfold t in Ht23. rewrite Tv_digit_high in Ht23 by lia. lia. }
    destruct (split_at W (S j) Hj) as (u & x & v' & EW & Hv').
    assert (Et : t = tdg x) by (unfold t; rewrite EW, <- Hv', Tv_digit; reflexivity).
    destruct (app_last_split u x v' w b ltac:(rewrite <- EW; reflexivity) ltac:(intro E; subst v'; discriminate))
      as (v & -> & Ew).
    rewrite length_app in Hv'. cbn [length] in Hv'. assert (Hvj : length v = j) by lia.
    assert (Hnx : nfz x = true).
    { rewrite Ew in Hnf. apply NF_app in Hnf as [_ Hxv]. inversion Hxv; assumption. }
    assert (Hx : x = pA \/ x = pB) by (destruct x; cbn in Et, Hnx; try discriminate; auto; lia).
    assert (EW2 : W = u ++ x :: v ++ [b]) by (rewrite EW; reflexivity).
    exists W, (u ++ dec x :: v ++ [inc b]). repeat split; try assumption.
    + apply dec_NF; [rewrite <- Ew; exact Hnf | exact Hb].
    + rewrite <- HlW, EW2. rewrite !length_app. cbn [length]. rewrite !length_app. reflexivity.
    + rewrite <- Hval, EW2, EL, <- Hvj. apply dec_val; assumption.
    + pose proof (dec_sD u x v b Hx) as Es. rewrite <- EW2, HsD in Es.
      destruct Hb as [-> | ->]; cbn [Dnext inc dlt] in Es |- *; lia.
    + rewrite EW2. apply dec_cellsW; assumption.
  -
    destruct (t <=? 1)%N eqn:Ht1; [|discriminate]. apply N.leb_le in Ht1.
    destruct (borrowC (Tv W) (4 * 4 ^ N.of_nat (S (S j))) fuel) as [c|] eqn:Ebc; [|discriminate].
    rewrite <- pow4_S in Ebc. destruct (borrowC_spec _ _ _ _ Ebc) as [H2 H0].
    set (p := S (S j)) in *.
    assert (Hh : (S (c + p) <= S (length w))%nat).
    { destruct (Nat.le_gt_cases (S (c + p)) (S (length w))) as [|Hc]; [assumption|].
      rewrite Tv_digit_high in H2 by (unfold W; rewrite length_app; cbn; lia). discriminate. }
    destruct (lowW_split w b (S (c + p)) Hnf Htb Hh) as [u Eu]. fold W in Eu.
    rewrite (lowW_pat (Tv W) p c) in Eu.
    2: { replace (S (c + p)) with (c + S p)%nat by lia. exact H2. }
    2: { intros k Hk. replace (S (k + p)) with (k + S p)%nat by lia. apply H0. exact Hk. }
    unfold p in Eu.
    rewrite (lowW_S (Tv W) (S j)) in Eu. fold t in Eu.
    set (x := pairOf t) in Eu.
    assert (Hx : x = pD \/ x = pC) by (unfold x, pairOf; destruct (N.eqb_spec t 0); [auto|];
                                          destruct (N.eqb_spec t 1); [auto | lia]).
    pose proof (lowW_length (Tv W) (S j)) as Hl.
    destruct (exists_last (l := lowW (Tv W) (S j)) ltac:(intro E; rewrite E in Hl; discriminate)) as (v & y & Ev).
    rewrite Ev in Eu, Hl. rewrite length_app in Hl. cbn [length] in Hl.
    assert (Hvj : length v = j) by lia.
    assert (Eu' : w ++ [pD] = (u ++ pB :: repeat pD c ++ x :: v) ++ [y]).
    { rewrite Eu. rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. }
    apply app_inj_tail in Eu' as [Ew _].
    assert (EW2 : W = u ++ pB :: repeat pD c ++ x :: v ++ [b])
      by (unfold W; rewrite Ew, <- !app_assoc; cbn [app]; rewrite <- !app_assoc; reflexivity).
    exists W, (u ++ pC :: repeat pA c ++ incc x :: v ++ [inc b]). repeat split; try assumption.
    + apply bor_NF; [rewrite <- Ew; exact Hnf | exact Hx | exact Hb].
    + rewrite <- HlW, EW2. rewrite !length_app. cbn [length]. rewrite !length_app, !repeat_length. cbn [length].
      rewrite !length_app. reflexivity.
    + rewrite <- Hval, EW2, EL, <- Hvj. apply bor_val; assumption.
    + pose proof (bor_sD u c x v b Hx) as Es. rewrite <- EW2, HsD in Es.
      destruct Hb as [-> | ->]; cbn [Dnext inc dlt] in Es |- *; lia.
    + rewrite EW2. apply bor_cellsW; assumption.
Qed.
Theorem stepW P xm W W' k1 G H : okW W -> length W = P -> okW W' -> NF W' -> length W' = P ->
  valW W' + k1 = valW W -> 3 * k1 + cellsW W' + 2 = G + cellsW W -> 2 <= G -> okW (W' ++ [pDp]) ->
  stepb P (sOf xm (LpN P) (valW W)) G H (k1, 2%nat, 0%nat, S P, sOf xm (LpN (S P)) (valW (W' ++ [pDp]))) = Some H /\
  InvB (S P) (valW (W' ++ [pDp])) (sD W') pDp.
Proof.
  intros Hok HlW Hok' HnW' HlW' Hv Hc HG Hok2.
  set (rho := valW W) in *. set (rho' := valW W') in *.
  destruct (okW_blk W Hok) as [HltW HbW]. rewrite HlW in HbW, HltW. fold rho in HbW, HltW.
  destruct (okW_blk W' Hok') as [HltW' HbW']. rewrite HlW' in HbW', HltW'. fold rho' in HbW', HltW'.
  destruct (okW_blk (W' ++ [pDp]) Hok2) as [HltW2 HbW2].
  rewrite length_app, HlW' in HbW2, HltW2. cbn [length] in HbW2, HltW2. rewrite Nat.add_1_r in HbW2, HltW2.
  set (rho2 := valW (W' ++ [pDp])) in *.
  split.
  2: { exists W'. refine (conj Hok2 (conj HnW' (conj _ (conj eq_refl (conj _ (or_introl eq_refl))))));
         [lia | rewrite sD_app; cbn [sD dlt]; lia]. }
  unfold stepb.
  assert (Es : (sOf xm (LpN P) rho - k1)%N = sOf xm (LpN P) rho') by (unfold sOf; destruct xm; lia).
  pose proof (cellsO_blk P xm rho HltW) as C1. rewrite HbW in C1.
  pose proof (cellsO_blk P xm rho' HltW') as C2. rewrite HbW' in C2. rewrite <- Es in C2.
  assert (Hb1 : ((k1 <=? sOf xm (LpN P) rho) && (sOf xm (LpN P) rho <=? 2 * LpN P) &&
                 (usedFN (FO P tE) (sOf xm (LpN P) rho) k1 + N.of_nat 2 =? G))%N = true).
  { unfold usedFN. apply andb_true_intro; split; [apply andb_true_intro; split|].
    - apply N.leb_le. unfold sOf; destruct xm; lia.
    - apply N.leb_le. unfold sOf; destruct xm; lia.
    - apply N.eqb_eq. rewrite C1, C2. lia. }
  rewrite Hb1. cbn [iterC].
  assert (EY : enc (phiON P (sOf xm (LpN P) rho - k1)) ++ dgt 2 ++ [T0] = enc (phiON (S P) (sOf xm (LpN (S P)) rho2))).
  { rewrite Es, phiON_sOf by exact HltW'. rewrite phiON_sOf by exact HltW2.
    rewrite HbW', HbW2, dg_app.
    change (dgt 2 ++ [T0]) with (enc [2%nat; 0%nat]). rewrite <- enc_app. f_equal.
    cbn [pdig dg app]. rewrite <- !app_assoc. cbn [app]. reflexivity. }
  rewrite EY, lin3s5_rts_refl.
  replace ((N.of_nat 0 <=? H)%N) with true by (symmetry; apply N.leb_le; lia).
  replace ((sOf xm (LpN (S P)) rho2 <=? 2 * LpN (S P))%N) with true
    by (symmetry; apply N.leb_le; unfold sOf; destruct xm; lia).
  cbn [andb]. f_equal. lia.
Qed.
Definition critbH (P : nat) (T D : N) (h : nat) : bool :=
  if Nat.leb P h then okb (lowW T P)
  else ((D + 7 <=? 4 ^ N.of_nat h) && negb ((T / 4 ^ N.of_nat h) mod 4 =? 3) && okb (lowW T h))%bool.
Lemma critbH_ok W P h : NF W -> length W = P -> (1 <= h)%nat -> critbH P (Tv W) (sD W) h = true -> okW W.
Proof.
  intros Hn Hl Hh0. unfold critbH.
  destruct (Nat.leb_spec P h) as [Hh|Hh].
  - intro H. rewrite <- Hl in H. rewrite <- (app_nil_l W) in H at 1. rewrite lowW_eq in H by auto.
    exact (okb_ok _ H).
  - intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply N.leb_le in H1. apply negb_true_iff, N.eqb_neq in H2.
    destruct (split_at W (h - 1) ltac:(lia)) as (u & z & r & -> & Hr).
    assert (Hzr : length (z :: r) = h) by (cbn; lia).
    rewrite (lowW_eq h u (z :: r)) in H3 by (try exact Hzr; apply NF_app in Hn; apply Hn).
    replace h with (S (length r)) in H1, H2 by lia.
    rewrite Tv_digit in H2.
    apply okW_crit; [exact Hn | exact (okb_ok _ H3) | | exact H1].
    intro E. subst z. apply H2. reflexivity.
Qed.
Definition critb8 (P : nat) (T D : N) : bool :=
  let h := N.to_nat (N.log2 (D + 7) / 2 + 1) in
  (critbH P T D h || critbH P T D (S h) || critbH P T D (S (S h)) || critbH P T D (S (S (S h))))%bool.
Lemma critb8_ok W P : NF W -> length W = P -> critb8 P (Tv W) (sD W) = true -> okW W.
Proof.
  intros Hn Hl. unfold critb8. set (h := N.to_nat (N.log2 (sD W + 7) / 2 + 1)).
  assert (Hh : (1 <= h)%nat) by (unfold h; lia).
  intro H. repeat (apply orb_prop in H as [H|H]); refine (critbH_ok W P _ Hn Hl _ H); lia.
Qed.
Definition fastStepZ (P : nat) (rho D : N) (b : ps) (G : N) : option (N * N * N) :=
  match isP4 G with
  | Some Lj =>
    let T := 3 * rho - D in
    let Q := 3 * Lj + 1 in
    if ((T / Q) mod 4 <=? 1) && isDDp b then
      match borrowZ T (4 * Q) P with
      | Some _ =>
        let k1 := 2 * Lj - 1 in
        let rho' := rho - k1 in
        let D' := Dnext b D + 3 in
        if critb8 P (3 * rho' - D') D' then Some (k1, 4 * rho' - D', D') else None
      | None => None
      end
    else None
  | None => None
  end.
Definition fastStepC (P : nat) (rho D : N) (b : ps) (G : N) : option (N * N * N) :=
  match isP4 G with
  | Some Lj =>
    let rho' := rho - 2 * Lj in
    let D' := Dnext b D in
    if (patOK8 (3 * rho - D) (3 * Lj + 1) P && isDDp b && critb8 P (3 * rho' - D') D')%bool
    then Some (2 * Lj, 4 * rho' - D', D')
    else None
  | None => None
  end.
Definition fastStep8 (P : nat) (rho D : N) (b : ps) (G : N) : option (N * N * N) :=
  match fastStep P rho D b G with
  | Some r => Some r
  | None => match fastStepC P rho D b G with Some r => Some r | None => fastStepZ P rho D b G end
  end.
Lemma snoc_part W' D' : okW W' -> NF W' -> sD W' = D' ->
  okW (W' ++ [pDp]) /\ valW (W' ++ [pDp]) = 4 * valW W' - D'.
Proof.
  intros Hok Hn Hs. split; [apply snoc_ok; auto|].
  pose proof (val_snoc W' pDp Hn) as E. cbn [offp] in E. lia.
Qed.
Definition StepCore (P : nat) (rho G k1 rho2 D2 : N) : Prop :=
  exists W W', okW W /\ length W = P /\ valW W = rho /\ okW W' /\ NF W' /\ length W' = P /\ valW W' + k1 = rho /\
    3 * k1 + cellsW W' + 2 = G + cellsW W /\ 6 <= G /\ 1 <= k1 /\ sD W' = D2 /\ okW (W' ++ [pDp]) /\
    valW (W' ++ [pDp]) = rho2.
Lemma fastStepZ_core P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStepZ P rho D b G = Some (k1, rho2, D2) ->
  StepCore P rho G k1 rho2 D2.
Proof.
  intros HI Hf. unfold fastStepZ in Hf.
  destruct (isP4 G) as [Lj|] eqn:E4; [|discriminate].
  destruct (isP4_spec _ _ E4) as (j & EL & EG).
  destruct (((3 * rho - D) / (3 * Lj + 1)) mod 4 <=? 1) eqn:Et; [|discriminate].
  destruct (isDDp b) eqn:Eb; [|rewrite andb_false_r in Hf; discriminate]. rewrite andb_true_r in Hf.
  destruct (borrowZ (3 * rho - D) (4 * (3 * Lj + 1)) P) as [c|] eqn:Ebc; [|discriminate].
  destruct (critb8 P (3 * (rho - (2 * Lj - 1)) - (Dnext b D + 3)) (Dnext b D + 3)) eqn:Ec; [|discriminate].
  injection Hf as Ek Er Ed.
  assert (Ek' : k1 = 2 * Lj - 1) by (rewrite <- Ek; reflexivity).
  assert (Er' : rho2 = 4 * (rho - (2 * Lj - 1)) - (Dnext b D + 3)) by (rewrite <- Er; reflexivity).
  assert (Ed' : D2 = Dnext b D + 3) by (rewrite <- Ed; reflexivity).
  clear Ek Er Ed. subst k1 rho2 D2.
  apply N.leb_le in Et.
  destruct (jump_coreZ P rho D b j Lj c P HI EL Et Ebc) as (W & W' & Hok & HlW & HvW & HnW' & HlW' & HvW' & EsD & EcW).
  pose proof (LpN_pos (S j)) as HL1. pose proof (LpN_S j) as HL2. pose proof (LpN_pos j) as HL3.
  pose proof (T_rel W') as ET'.
  assert (Hok' : okW W').
  { apply (critb8_ok W' P HnW' HlW'). replace (Tv W') with (3 * (rho - (2 * Lj - 1)) - (Dnext b D + 3)) by lia.
    rewrite EsD. exact Ec. }
  destruct (snoc_part W' _ Hok' HnW' EsD) as [Hok2 Ev2].
  exists W, W'. repeat split; try assumption; lia.
Qed.
Lemma fastStepC_core P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStepC P rho D b G = Some (k1, rho2, D2) ->
  StepCore P rho G k1 rho2 D2.
Proof.
  intros HI Hf. unfold fastStepC in Hf.
  destruct (isP4 G) as [Lj|] eqn:E4; [|discriminate].
  destruct (isP4_spec _ _ E4) as (j & EL & EG).
  destruct (patOK8 (3 * rho - D) (3 * Lj + 1) P && isDDp b &&
            critb8 P (3 * (rho - 2 * Lj) - Dnext b D) (Dnext b D))%bool eqn:Ec; [|discriminate].
  injection Hf as Ek Er Ed.
  assert (Ek' : k1 = 2 * Lj) by (rewrite <- Ek; reflexivity).
  assert (Er' : rho2 = 4 * (rho - 2 * Lj) - Dnext b D) by (rewrite <- Er; reflexivity).
  assert (Ed' : D2 = Dnext b D) by (rewrite <- Ed; reflexivity).
  clear Ek Er Ed. subst k1 rho2 D2.
  apply andb_prop in Ec as [Ec Hcr]. apply andb_prop in Ec as [Hp _].
  destruct (jump_core8 P rho D b j Lj P HI EL Hp) as (W & W' & Hok & HlW & HvW & HnW' & HlW' & HvW' & EsD & EcW).
  pose proof (LpN_pos (S j)) as HL1.
  pose proof (T_rel W') as ET'.
  assert (Hok' : okW W').
  { apply (critb8_ok W' P HnW' HlW'). replace (Tv W') with (3 * (rho - 2 * Lj) - Dnext b D) by lia.
    rewrite EsD. exact Hcr. }
  destruct (snoc_part W' _ Hok' HnW' EsD) as [Hok2 Ev2].
  exists W, W'. repeat split; try assumption; lia.
Qed.
Lemma fastStep_core P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStep P rho D b G = Some (k1, rho2, D2) ->
  StepCore P rho G k1 rho2 D2.
Proof.
  intros HI Hf.
  destruct (fast_core _ _ _ _ _ _ _ _ HI Hf) as (Lj & j & W & W' & E4 & EL & EG & Ek & Hok & HlW & HvW & Hok' & HnW' &
    HlW' & HvW' & Hge & EsD & EcW & Er2 & Esn & Hok2 & _).
  pose proof (LpN_pos (S j)) as HL1.
  exists W, W'. repeat split; try assumption; lia.
Qed.
Theorem fastStep8_core P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStep8 P rho D b G = Some (k1, rho2, D2) ->
  StepCore P rho G k1 rho2 D2.
Proof.
  intros HI. unfold fastStep8.
  destruct (fastStep P rho D b G) as [r|] eqn:E1.
  - intro E. injection E as ->. exact (fastStep_core _ _ _ _ _ _ _ _ HI E1).
  - destruct (fastStepC P rho D b G) as [r|] eqn:E2.
    + intro E. injection E as ->. exact (fastStepC_core _ _ _ _ _ _ _ _ HI E2).
    + intro E. exact (fastStepZ_core _ _ _ _ _ _ _ _ HI E).
Qed.
Theorem fastStep8_ok P xm rho D b G H k1 rho2 D2 : InvB P rho D b -> fastStep8 P rho D b G = Some (k1, rho2, D2) ->
  stepb P (sOf xm (LpN P) rho) G H (k1, 2%nat, 0%nat, S P, sOf xm (LpN (S P)) rho2) = Some H /\
  InvB (S P) rho2 D2 pDp.
Proof.
  intros HI Hf.
  destruct (fastStep8_core _ _ _ _ _ _ _ _ HI Hf) as (W & W' & Hok & HlW & HvW & Hok' & HnW' & HlW' & HvW' & Hc &
    HG & Hk & EsD & Hok2 & Ev2).
  pose proof (stepW P xm W W' k1 G H Hok HlW Hok' HnW' HlW' ltac:(lia) Hc ltac:(lia) Hok2) as [S1 S2].
  rewrite Ev2, HvW, EsD in *. split; assumption.
Qed.
Definition fastOf8 (P : nat) (f : option fstate) (G : N) : option (N * fstate) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    match fastStep8 P rho Dv b G with
    | Some (k1, rho2, D2) => Some (k1, ((4 * LP + 1)%N, xm, rho2, D2, pDp))
    | None => None
    end
  | None => None
  end.
Fixpoint chainF8 (fu fc : nat) (P : nat) (s G : N) (f : option fstate) (Hs : list N) {struct Hs}
  : option ((nat * N * nat) * N) :=
  match Hs with
  | H :: Hs' =>
    match fastOf8 P f G with
    | Some (k1, (LP2, xm, rho2, D2, b2)) =>
      match chainF8 fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs' with
      | Some (r, i) => Some (r, (3 * k1 + i)%N)
      | None => None
      end
    | None =>
      match slowStep fu fc P s G H with
      | Some (st, G') =>
        let '(_, _, _, P2, s2) := st in
        match chainF8 fu fc P2 s2 G' (anaS P2 s2) Hs' with
        | Some (r, i) => Some (r, (stepIncN st + i)%N)
        | None => None
        end
      | None => None
      end
    end
  | [] =>
    match finalStep fu fc P s G with
    | Some (fin, r) => Some (r, stepIncN fin)
    | None => None
    end
  end.
Lemma fastOf8_ok P s f G k1 LP2 xm rho2 D2 b2 H : FInv P s f -> fastOf8 P f G = Some (k1, (LP2, xm, rho2, D2, b2)) ->
  stepb P s G H (k1, 2%nat, 0%nat, S P, sOf xm LP2 rho2) = Some H /\ FInv (S P) (sOf xm LP2 rho2) (Some (LP2, xm, rho2, D2, b2)).
Proof.
  destruct f as [[[[[LP xm0] rho] D] b]|]; [|discriminate]. intros (-> & -> & HI). cbn [fastOf8].
  destruct (fastStep8 P rho D b G) as [[[k rho2'] D2']|] eqn:Ef; [|discriminate].
  intro E. injection E as <- <- <- <- <- <-.
  destruct (fastStep8_ok P xm0 rho D b G H k rho2' D2' HI Ef) as [Hs HI2].
  split; [exact Hs|]. split; [reflexivity|]. split; [reflexivity|exact HI2].
Qed.
Theorem chainF8_sound fu fc Hs : forall P s G f r i, FInv P s f -> chainF8 fu fc P s G f Hs = Some (r, i) ->
  exists cs fin, chainb P s G Hs cs fin = Some r /\ chainIncN cs fin = i.
Proof.
  induction Hs as [|H Hs IH]; intros P s G f r i HF Hc; cbn [chainF8] in Hc.
  - destruct (finalStep fu fc P s G) as [[fin r']|] eqn:Ef; [|discriminate]. injection Hc as <- <-.
    exists (@nil step), fin. split; [cbn [chainb]; exact (finalStep_ok _ _ _ _ _ _ _ Ef) | reflexivity].
  - destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|] eqn:EF.
    + destruct (chainF8 fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs) as [[r' i']|] eqn:ER;
        [|discriminate].
      injection Hc as <- <-.
      destruct (fastOf8_ok P s f G k1 LP2 xm rho2 D2 b2 H HF EF) as [Hst HF2].
      destruct (IH _ _ _ _ _ _ HF2 ER) as (cs & fin & Hcb & Hi).
      exists ((k1, 2%nat, 0%nat, S P, sOf xm LP2 rho2) :: cs), fin. split.
      * cbn [chainb]. rewrite Hst. exact Hcb.
      * change (chainIncN (_ :: cs) fin) with (stepIncN (k1, 2%nat, 0%nat, S P, sOf xm LP2 rho2) + chainIncN cs fin)%N.
        rewrite Hi. transitivity (3 * k1 + i')%N; [cbv [stepIncN]; lia | destruct k1; reflexivity].
    + destruct (slowStep fu fc P s G H) as [[st G']|] eqn:ES; [|discriminate].
      destruct st as [[[[k1 gc] k2] P2] s2].
      destruct (chainF8 fu fc P2 s2 G' (anaS P2 s2) Hs) as [[r' i']|] eqn:ER; [|discriminate].
      injection Hc as <- <-.
      destruct (IH _ _ _ _ _ _ (anaS_ok P2 s2) ER) as (cs & fin & Hcb & Hi).
      exists ((k1, gc, k2, P2, s2) :: cs), fin. split.
      * cbn [chainb]. rewrite (slowStep_ok _ _ _ _ _ _ _ _ ES). exact Hcb.
      * change (chainIncN (_ :: cs) fin) with (stepIncN (k1, gc, k2, P2, s2) + chainIncN cs fin)%N.
        rewrite Hi. reflexivity.
Qed.
Definition childRun8 (fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHead fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainF8 fu fc P0 s0 G0 (anaS P0 s0) (gapsF (P - 1) ++ [6%N]) with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRun8_spec fs fu fc P rho gbc r :
  childRun8 fs fu fc P rho gbc = Some r -> exists ct, childChk P rho gbc ct = Some r.
Proof.
  unfold childRun8.
  destruct (genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|discriminate].
  destruct (childChkHead P rho gbc (k1, gc, kr, P0, s0)) as [[G0 c]|] eqn:EH; [|discriminate].
  rewrite gapsF_eq.
  destruct (chainF8 fu fc P0 s0 G0 (anaS P0 s0) (gapsN (P - 1) ++ [6%N])) as [[[[P' s'] uf] i]|] eqn:EC;
    [|discriminate].
  intro H. destruct (chainF8_sound _ _ _ _ _ _ _ _ _ (anaS_ok P0 s0) EC) as (cs & fin & Hcb & Hi).
  exists (k1, gc, kr, P0, s0, cs, fin). apply childChk_split. rewrite EH, Hcb. rewrite <- H.
  unfold incOf. rewrite Hi. reflexivity.
Qed.
Local Close Scope N_scope.
