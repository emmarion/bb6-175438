From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3s5_child lin3s7_blk lin3s7_cells.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition isP4 (G : N) : option N :=
  let Lj := (G / 6)%N in let Q := (3 * Lj + 1)%N in let e := N.log2 Q in
  if ((G =? 6 * Lj)%N && N.even e && (4 <=? e)%N && (Q =? 2 ^ e)%N)%bool then Some Lj else None.
Lemma isP4_spec G Lj : isP4 G = Some Lj -> exists j, Lj = LpN (S j) /\ G = (6 * Lj)%N.
Proof.
  unfold isP4. set (e := N.log2 (3 * (G / 6) + 1)).
  destruct ((G =? 6 * (G / 6))%N && N.even e && (4 <=? e)%N && (3 * (G / 6) + 1 =? 2 ^ e)%N)%bool eqn:E;
    [|discriminate].
  intro H. injection H as <-. repeat (apply andb_prop in E as [E ?]).
  match goal with H1 : N.even e = true, H2 : (4 <=? e)%N = true, H3 : (_ =? 2 ^ e)%N = true |- _ =>
    apply N.even_spec in H1; destruct H1 as [k Hk]; apply N.leb_le in H2; apply N.eqb_eq in H3; rename H3 into HQ end.
  apply N.eqb_eq in E.
  exists (N.to_nat k - 2)%nat.
  pose proof (lin3e0_fastphi.LpN_q (S (N.to_nat k - 2))) as Hq.
  replace (N.of_nat (S (S (N.to_nat k - 2)))) with k in Hq by lia.
  rewrite Hk, N.pow_mul_r in HQ. change (2 ^ 2)%N with 4%N in HQ.
  split; lia.
Qed.
Definition isDDp (b : ps) : bool := match b with pDp | pD => true | _ => false end.
Definition Dnext (b : ps) (D : N) : N := match b with pDp => (D + 2)%N | _ => (D - 2)%N end.
Definition critb (P : nat) (T D : N) : bool :=
  let h := N.to_nat (N.log2 (D + 7) / 2 + 1) in
  if Nat.leb P h then okb (lowW T P)
  else ((D + 7 <=? 4 ^ N.of_nat h)%N && negb ((T / 4 ^ N.of_nat h) mod 4 =? 3)%N && okb (lowW T h))%bool.
Lemma critb_ok W P : NF W -> length W = P -> critb P (Tv W) (sD W) = true -> okW W.
Proof.
  intros Hn Hl. unfold critb. set (h := N.to_nat (N.log2 (sD W + 7) / 2 + 1)).
  destruct (Nat.leb_spec P h) as [Hh|Hh].
  - intro H. rewrite <- Hl in H. rewrite <- (app_nil_l W) in H at 1. rewrite lowW_eq in H by auto.
    exact (okb_ok _ H).
  - intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
    apply N.leb_le in H1. apply negb_true_iff, N.eqb_neq in H2.
    assert (Hh0 : (1 <= h)%nat) by (unfold h; lia).
    destruct (split_at W (h - 1) ltac:(lia)) as (u & z & r & -> & Hr).
    assert (Hzr : length (z :: r) = h) by (cbn; lia).
    rewrite (lowW_eq h u (z :: r)) in H3 by (try exact Hzr; apply NF_app in Hn; apply Hn).
    replace h with (S (length r)) in H1, H2 by lia.
    rewrite Tv_digit in H2.
    apply okW_crit; [exact Hn | exact (okb_ok _ H3) | | exact H1].
    intro E. subst z. apply H2. reflexivity.
Qed.
Fixpoint borrowC (T Q : N) (fuel : nat) : option nat :=
  match fuel with
  | O => None
  | S f => let d := ((T / Q) mod 4)%N in
           if (d =? 0)%N then option_map S (borrowC T (4 * Q) f) else if (d =? 2)%N then Some O else None
  end.
Lemma borrowC_spec T fuel : forall n c, borrowC T (4 ^ N.of_nat n) fuel = Some c ->
  ((T / 4 ^ N.of_nat (c + n)) mod 4 = 2)%N /\ (forall k, (k < c)%nat -> ((T / 4 ^ N.of_nat (k + n)) mod 4 = 0)%N).
Proof.
  induction fuel as [|f IH]; intros n c H; cbn [borrowC] in H; [discriminate|].
  destruct (N.eqb_spec ((T / 4 ^ N.of_nat n) mod 4) 0) as [E0|E0].
  - destruct (borrowC T (4 * 4 ^ N.of_nat n) f) as [c'|] eqn:Ec; [|discriminate]. cbn in H. injection H as <-.
    rewrite <- pow4_S in Ec. destruct (IH _ _ Ec) as [H1 H2]. split.
    + replace (S c' + n)%nat with (c' + S n)%nat by lia. exact H1.
    + intros [|k] Hk; [exact E0|]. replace (S k + n)%nat with (k + S n)%nat by lia. apply H2. lia.
  - destruct (N.eqb_spec ((T / 4 ^ N.of_nat n) mod 4) 2) as [E2|]; [|discriminate].
    injection H as <-. split; [exact E2 | intros k Hk; lia].
Qed.
Definition patOK (T Q : N) : bool :=
  let t := ((T / Q) mod 4)%N in
  if ((t =? 2) || (t =? 3))%N%bool then true
  else if (t <=? 1)%N then match borrowC T (4 * Q) 64 with Some _ => true | None => false end
  else false.
Definition fastStep (P : nat) (rho D : N) (b : ps) (G : N) : option (N * N * N) :=
  match isP4 G with
  | Some Lj =>
    let rho' := (rho - 2 * Lj)%N in
    let D' := Dnext b D in
    if (patOK (3 * rho - D)%N (3 * Lj + 1)%N && isDDp b && critb P (3 * rho' - D')%N D')%bool
    then Some ((2 * Lj)%N, (4 * rho' - D')%N, D')
    else None
  | None => None
  end.
Definition InvB (P : nat) (rho D : N) (b : ps) : Prop :=
  exists w, okW (w ++ [b]) /\ NF w /\ S (length w) = P /\ valW (w ++ [b]) = rho /\ sD (w ++ [b]) = D /\
            (b = pDp \/ b = pD).
Lemma jump_core P rho D b j Lj : InvB P rho D b -> Lj = LpN (S j) -> patOK (3 * rho - D)%N (3 * Lj + 1)%N = true ->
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
  unfold patOK in Hp.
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
    destruct (borrowC (Tv W) (4 * 4 ^ N.of_nat (S (S j))) 64) as [c|] eqn:Ebc; [|discriminate].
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
Lemma fast_core P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStep P rho D b G = Some (k1, rho2, D2) ->
  exists Lj j W W', isP4 G = Some Lj /\ Lj = LpN (S j) /\ G = (6 * Lj)%N /\ k1 = (2 * Lj)%N /\
    okW W /\ length W = P /\ valW W = rho /\
    okW W' /\ NF W' /\ length W' = P /\ valW W' = (rho - 2 * Lj)%N /\ (rho - 2 * Lj + 2 * Lj = rho)%N /\
    sD W' = D2 /\ (cellsW W' + 2 = cellsW W)%N /\ (4 * (rho - 2 * Lj) - D2 = rho2)%N /\
    (valW (W' ++ [pDp]) + D2 = 4 * valW W')%N /\ okW (W' ++ [pDp]) /\ (b = pDp -> D2 = D + 2)%N.
Proof.
  intros HI Hf. unfold fastStep in Hf.
  destruct (isP4 G) as [Lj|] eqn:E4; [|discriminate].
  destruct (isP4_spec _ _ E4) as (j & EL & EG).
  destruct (patOK (3 * rho - D)%N (3 * Lj + 1)%N && isDDp b &&
            critb P (3 * (rho - 2 * Lj) - Dnext b D)%N (Dnext b D))%bool eqn:Ec; [|discriminate].
  injection Hf as <- <- <-.
  apply andb_prop in Ec as [Ec Hcr]. apply andb_prop in Ec as [Hp _].
  destruct (jump_core P rho D b j Lj HI EL Hp) as (W & W' & Hok & HlW & HvW & HnW' & HlW' & HvW' & EsD & EcW).
  pose proof (T_rel W') as ET'.
  assert (Hok' : okW W').
  { apply (critb_ok W' P HnW' HlW'). replace (Tv W') with (3 * (rho - 2 * Lj) - Dnext b D)%N by lia.
    rewrite EsD. exact Hcr. }
  pose proof (val_snoc W' pDp HnW') as Esn. cbn [offp] in Esn.
  exists Lj, j, W, W'. repeat split; try assumption; try lia.
  - apply snoc_ok; [exact Hok' | exact HnW' | left; reflexivity].
  - intros ->. cbn [Dnext]. reflexivity.
Qed.
Definition fstate : Type := (N * bool * N * N * ps)%type.
Definition anaS (P : nat) (s : N) : option fstate :=
  let LP := lin3e0_fastphi.LpF P in
  if (s =? 0)%N then None else
  let xm := (s <=? LP)%N in
  let rho := if xm then (s - 1)%N else (s - LP - 1)%N in
  if (rho <? LP)%N then
    let W := lin3e1b_fastphi2.blkW2 P rho in
    let b := last W pA in
    if (Nat.ltb 0 P && nfb (removelast W) && isDDp b)%bool then Some (LP, xm, rho, sD W, b) else None
  else None.
Definition FInv (P : nat) (s : N) (f : option fstate) : Prop :=
  match f with
  | None => True
  | Some (LP, xm, rho, Dv, b) => LP = LpN P /\ s = sOf xm LP rho /\ InvB P rho Dv b
  end.
Lemma anaS_ok P s : FInv P s (anaS P s).
Proof.
  unfold anaS. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec s 0) as [|Hs0]; [exact I|].
  set (xm := (s <=? LpN P)%N).
  set (rho := if xm then (s - 1)%N else (s - LpN P - 1)%N).
  destruct (N.ltb_spec rho (LpN P)) as [Hr|]; [|exact I].
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq.
  destruct (Nat.ltb 0 P && nfb (removelast (blkN P rho)) && isDDp (last (blkN P rho) pA))%bool eqn:E; [|exact I].
  apply andb_prop in E as [E Hb]. apply andb_prop in E as [HP Hn]. apply Nat.ltb_lt in HP.
  set (W := blkN P rho) in *.
  assert (HW : W <> []) by (intro E; pose proof (blkN_length P rho) as HL; fold W in HL; rewrite E in HL; cbn in HL; lia).
  pose proof (app_removelast_last pA HW) as EW.
  assert (Hf : fzl W = true) by (rewrite EW; apply fzl_nfb; exact Hn).
  destruct (blk_okW P rho Hr Hf) as [Hok Hv]. fold W in Hok, Hv.
  split; [reflexivity|]. split.
  - unfold sOf, rho, xm. destruct (N.leb_spec s (LpN P)); lia.
  - exists (removelast W). rewrite <- EW. repeat split; try assumption.
    + exact (nfb_NF _ Hn).
    + pose proof (blkN_length P rho) as HL. fold W in HL. rewrite EW, length_app in HL. cbn in HL. lia.
    + destruct (last W pA); cbn in Hb; try discriminate; auto.
Qed.
Definition slowStep (fu fc : nat) (P : nat) (s G H : N) : option (step * N) :=
  let c0 := cellsD (phiOW P s) in
  match jumpHint2 fu P s G c0 (-2)%Z with
  | None => None
  | Some (k1, Dk) =>
    let gc := N.to_nat (G - usedD c0 k1 Dk) in
    if stepOK P s G c0 k1 Dk gc then
      let X := enc Dk ++ dgt gc ++ [T0] in
      match canonHint 16 fc X tE with
      | Some (k2, P2, s2, D2) =>
        match iterC k2 X tE with
        | Some (Y, tE, u) =>
          if (rts_eqb Y (enc D2) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N)%bool
          then Some ((k1, gc, k2, P2, s2), (H - N.of_nat u)%N) else None
        | _ => None
        end
      | None => None
      end
    else None
  end.
Lemma slowStep_ok fu fc P s G H st G' : slowStep fu fc P s G H = Some (st, G') -> stepb P s G H st = Some G'.
Proof.
  unfold slowStep.
  destruct (jumpHint2 fu P s G (cellsD (phiOW P s)) (-2)%Z) as [[k1 Dk]|] eqn:EJ; [|discriminate].
  pose proof (jumpHint2_spec _ _ _ _ _ _ _ _ EJ) as EDk; subst Dk.
  destruct (stepOK P s G (cellsD (phiOW P s)) k1 (phiOW P (s - k1))
              (N.to_nat (G - usedD (cellsD (phiOW P s)) k1 (phiOW P (s - k1))))) eqn:EOK; [|discriminate].
  apply stepOK_b in EOK.
  set (gc := N.to_nat (G - usedD (cellsD (phiOW P s)) k1 (phiOW P (s - k1)))) in *.
  destruct (canonHint 16 fc (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0]) tE) as [[[[k2 P2] s2] D2]|] eqn:EH;
    [|discriminate].
  pose proof (canonHint_spec _ _ _ _ _ _ _ _ EH) as ED2. subst D2.
  destruct (iterC k2 (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0]) tE) as [[[Y [| | | |]] u]|] eqn:EI;
    try discriminate.
  destruct (rts_eqb Y (enc (phiOW P2 s2)) && (N.of_nat u <=? H)%N && (s2 <=? 2 * LpN P2)%N)%bool eqn:EY;
    [|discriminate].
  intro Hc. injection Hc as <- <-.
  unfold stepb. rewrite EOK. rewrite <- phiONW2_eq, EI, <- phiONW2_eq, EY. reflexivity.
Qed.
Definition finalStep (fu fc : nat) (P : nat) (s G : N) : option (step * (nat * N * nat)) :=
  let c0 := cellsD (phiOW P s) in
  match jumpHint2 fu P s G c0 (-2)%Z with
  | None => None
  | Some (k1, Dk) =>
    let gc := N.to_nat (G - usedD c0 k1 Dk) in
    if stepOK P s G c0 k1 Dk gc then
      let X := enc Dk ++ dgt gc ++ [T0; T1; T0] in
      match canonHint 1 fc X t1 with
      | Some (kf, Pf, sf, Df) =>
        match iterC kf X t1 with
        | Some (Y, t1, u) => if rts_eqb Y (enc Df) then Some ((k1, gc, kf, Pf, sf), (Pf, sf, u)) else None
        | _ => None
        end
      | None => None
      end
    else None
  end.
Lemma finalStep_ok fu fc P s G fin r : finalStep fu fc P s G = Some (fin, r) -> finalb P s G fin = Some r.
Proof.
  unfold finalStep.
  destruct (jumpHint2 fu P s G (cellsD (phiOW P s)) (-2)%Z) as [[k1 Dk]|] eqn:EJ; [|discriminate].
  pose proof (jumpHint2_spec _ _ _ _ _ _ _ _ EJ) as EDk; subst Dk.
  destruct (stepOK P s G (cellsD (phiOW P s)) k1 (phiOW P (s - k1))
              (N.to_nat (G - usedD (cellsD (phiOW P s)) k1 (phiOW P (s - k1))))) eqn:EOK; [|discriminate].
  apply stepOK_b in EOK.
  set (gc := N.to_nat (G - usedD (cellsD (phiOW P s)) k1 (phiOW P (s - k1)))) in *.
  destruct (canonHint 1 fc (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1) as [[[[kf Pf] sf] Df]|] eqn:EH;
    [|discriminate].
  pose proof (canonHint_spec _ _ _ _ _ _ _ _ EH) as EDf. subst Df.
  destruct (iterC kf (enc (phiOW P (s - k1)) ++ dgt gc ++ [T0; T1; T0]) t1) as [[[Y [| | | |]] u]|] eqn:EI;
    try discriminate.
  destruct (rts_eqb Y (enc (phiOW Pf sf))) eqn:EY; [|discriminate].
  intro Hc. injection Hc as <- <-.
  unfold finalb. rewrite EOK. rewrite <- phiONW2_eq, EI, <- phiONW2_eq, EY. reflexivity.
Qed.
Fixpoint upL (k : nat) (Lj : N) (acc : list N) : list N :=
  match k with O => acc | S k' => upL k' (4 * Lj + 1)%N ((6 * (4 * Lj + 1))%N :: acc) end.
Definition gapsF (q : nat) : list N := upL q 1%N [].
Lemma upL_eq k : forall m, upL k (LpN m) (gapsN m) = gapsN (m + k).
Proof.
  induction k as [|k IH]; intro m; cbn [upL]; [rewrite Nat.add_0_r; reflexivity|].
  replace (m + S k)%nat with (S m + k)%nat by lia. rewrite <- IH. f_equal.
  unfold gapsN. rewrite seq_S, rev_app_distr. cbn [rev app map]. reflexivity.
Qed.
Lemma gapsF_eq q : gapsF q = gapsN q.
Proof. unfold gapsF. exact (upL_eq q 0). Qed.
