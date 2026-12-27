(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c6_to_m1_ucert d40_to_r20_jumpc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s7_child.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3s5_child lin3s7_blk lin3s7_cells List Arith
 Lia ZArith NArith Bool ListNotations.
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
    assert (Hvj : length v = j) by (clear - H2 Hl W p; lia).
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
      destruct Hb as [-> | ->]; cbn [Dnext inc dlt] in Es |- *; (clear - Es W p x; lia).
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
End lin3s7_child.

Module lin3s8_bor.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3m3_child lin3s5_child lin3s7_blk lin3s7_cells
 lin3s7_child List Arith Lia ZArith NArith Bool ListNotations.
Local Open Scope N_scope.
Definition decz (x : ps) : ps := match x with pC => pD | pA => pB | y => y end.
Theorem bor2_val u z c x v b : (z = pC \/ z = pA) -> (x = pD \/ x = pC) -> (b = pDp \/ b = pD) ->
  valW (u ++ decz z :: repeat pA c ++ incc x :: v ++ [inc b]) + 2 * LpN (S (length v))
  = valW (u ++ z :: repeat pD c ++ x :: v ++ [b]) + 1.
Proof.
  intros Hz Hx Hb.
  set (Y := x :: v ++ [b]). set (Z := incc x :: v ++ [inc b]).
  assert (HL : length Y = length Z) by (unfold Y, Z; cbn; rewrite !length_app; reflexivity).
  assert (HlZ : length Z = S (S (length v))) by (unfold Z; cbn; rewrite length_app; cbn; (clear;lia)).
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
    + intros [|k] Hk; [exact E0|]. replace (S k + n)%nat with (k + S n)%nat by lia. apply H2. clear - Hk;lia.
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
  replace (3 * rho - D) with (Tv W) in Ht1, Ebc by (clear - EL EQ ET W;lia). rewrite EQ in Ht1, Ebc.
  assert (Htb : tdg b = 0) by (destruct Hb as [-> | ->]; reflexivity).
  set (t := (Tv W / 4 ^ N.of_nat (S (S j))) mod 4) in Ht1.
  rewrite <- pow4_S in Ebc. destruct (borrowZ_spec _ _ _ _ Ebc) as [H2 H0].
  set (p := S (S j)) in *.
  assert (Hh : (S (c + p) <= S (length w))%nat).
  { destruct (Nat.le_gt_cases (S (c + p)) (S (length w))) as [|Hc]; [assumption|].
    rewrite Tv_digit_high in H2 by (unfold W; rewrite length_app; cbn; (clear - Hc p;lia)). destruct H2; discriminate. }
  destruct (lowW_split w b (S (c + p)) Hnf Htb Hh) as [u Eu]. fold W in Eu.
  set (dz := (Tv W / 4 ^ N.of_nat (c + S p)) mod 4) in H2.
  assert (Elz : lowW (Tv W) (S (c + p)) = pairOf dz :: repeat pD c ++ lowW (Tv W) p).
  { cbn [lowW]. replace (S (c + p)) with (c + S p)%nat by (clear - p;lia). fold dz. f_equal.
    apply lowW_zeros. intros k Hk. replace (S (k + p)) with (k + S p)%nat by lia. apply H0. exact Hk. }
  rewrite Elz in Eu.
  set (z := pairOf dz) in Eu.
  assert (Hz : z = pC \/ z = pA) by (apply pairOf_13; exact H2).
  unfold p in Eu.
  rewrite (lowW_S (Tv W) (S j)) in Eu. fold t in Eu.
  set (x := pairOf t) in Eu.
  assert (Hx : x = pD \/ x = pC) by (unfold x, pairOf; destruct (N.eqb_spec t 0); [auto|];
                                          destruct (N.eqb_spec t 1); [auto | (clear - Ht1 n n0 t;lia)]).
  pose proof (lowW_length (Tv W) (S j)) as Hl.
  destruct (exists_last (l := lowW (Tv W) (S j)) ltac:(intro E; rewrite E in Hl; discriminate)) as (v & y & Ev).
  rewrite Ev in Eu, Hl. rewrite length_app in Hl. cbn [length] in Hl.
  assert (Hvj : length v = j) by (clear - H2 Hl W dz p; lia).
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
    destruct Hb as [-> | ->]; cbn [Dnext inc dlt sD] in Es, Hsb |- *; (first [clear - Es H2 Hsb W dz p x z; (first [clear - Es Hsb W dz p x z; lia | clear - Es W dz p x z; lia | lia]) | clear - Es H2 W dz p x z; lia | lia]).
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
      destruct Hb as [-> | ->]; cbn [Dnext inc dlt] in Es |- *; (clear - EL EQ Es Ht23 W t;lia).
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
                                          destruct (N.eqb_spec t 1); [auto | (clear - Ht1 n n0 t;lia)]).
    pose proof (lowW_length (Tv W) (S j)) as Hl.
    destruct (exists_last (l := lowW (Tv W) (S j)) ltac:(intro E; rewrite E in Hl; discriminate)) as (v & y & Ev).
    rewrite Ev in Eu, Hl. rewrite length_app in Hl. cbn [length] in Hl.
    assert (Hvj : length v = j) by (clear - H2 Hl W p; lia).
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
      destruct Hb as [-> | ->]; cbn [Dnext inc dlt] in Es |- *; (clear - Es W p x; lia).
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
  { apply (critb8_ok W' P HnW' HlW'). replace (Tv W') with (3 * (rho - (2 * Lj - 1)) - (Dnext b D + 3)) by (clear - EL ET' EsD HL1 HL2 HL3 HvW'; lia).
    rewrite EsD. exact Ec. }
  destruct (snoc_part W' _ Hok' HnW' EsD) as [Hok2 Ev2].
  exists W, W'. repeat split; try assumption; (first [clear - EG EL ET' EcW EsD Ev2 HL1 HL2 HL3 HvW HvW'; lia | clear - EL ET' EsD HL1 HL2 HL3 HvW HvW'; lia | clear - EG EL ET' EcW EsD HL1 HL2 HL3 HvW HvW'; lia | clear - EG EL ET' EsD HL1 HL2 HL3 HvW HvW'; lia | clear - EL ET' EsD Ev2 HL1 HL2 HL3 HvW HvW'; lia | lia]).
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
End lin3s8_bor.

Module lin3r13_tlaw.
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3s7_child lin3s8_bor.
Local Open Scope N_scope.
Definition bD (b : ps) : N := match b with pD => 4 | _ => 0 end.
Lemma Tv_snocDp w : Tv (w ++ [pDp]) = 4 * Tv w.
Proof. rewrite Tv_app. cbn [Tv tdg length]. change (4 ^ N.of_nat 1) with 4. lia. Qed.
Lemma sD_snocDp w : sD (w ++ [pDp]) = sD w.
Proof. rewrite sD_app. cbn. lia. Qed.
Theorem fastStep8_T P rho D b G k1 rho2 D2 : InvB P rho D b -> fastStep8 P rho D b G = Some (k1, rho2, D2) ->
  D <= 3 * rho /\ D2 <= 3 * rho2 /\ G + 2 <= 3 * rho - D + bD b /\
  3 * rho2 - D2 = 4 * (3 * rho - D + bD b - (G + 2)).
Proof.
  intros HI Hf.
  pose proof HI as (w & Hokw & Hnw & Hlw & Hvw & Hsw & Hb).
  destruct (fastStep8_core _ _ _ _ _ _ _ _ HI Hf) as (W & W' & Hok & HlW & HvW & Hok' & HnW' & HlW' & HvW' & Hc &
    HG & Hk & EsD & Hok2 & Ev2).
  assert (EW : W = w ++ [b]).
  { destruct (okW_blk _ Hok) as [_ E1]. destruct (okW_blk _ Hokw) as [_ E2].
    rewrite length_app in E2. cbn [length] in E2. rewrite Nat.add_1_r, Hlw, Hvw in E2.
    rewrite HlW, HvW in E1. congruence. }
  subst W.
  pose proof (T_rel (w ++ [b])) as T1. rewrite Hvw, Hsw in T1.
  pose proof (T_rel W') as T2. rewrite EsD in T2.
  pose proof (T_rel (W' ++ [pDp])) as T3. rewrite Ev2, Tv_snocDp, sD_snocDp, EsD in T3.
  pose proof (cellsW_nf w Hnw) as C1. pose proof (cellsW_nf W' HnW') as C2. rewrite EsD, HlW' in C2.
  rewrite cellsW_app in Hc. rewrite sD_app in Hsw.
  assert (Lw : N.of_nat (length w) + 1 = N.of_nat P) by lia.
  destruct Hb as [->| ->]; cbn [cellsW ccl sD dlt bD] in *; (clear - C1 C2 EsD Ev2 HG Hc Hlw Hsw HvW' Hvw T2 T3;lia).
Qed.
Fixpoint fsRun (P : nat) (rho D : N) (b : ps) (gs : list N) : option (N * N * N) :=
  match gs with
  | [] => Some (0, rho, D)
  | G :: gs' =>
    match fastStep8 P rho D b G with
    | Some (k1, rho2, D2) =>
      match fsRun (S P) rho2 D2 pDp gs' with
      | Some (k, rho', D') => Some (k1 + k, rho', D')
      | None => None
      end
    | None => None
    end
  end.
Local Open Scope Z_scope.
Fixpoint tFold (T : Z) (gs : list N) : Z :=
  match gs with [] => T | G :: gs' => tFold (4 * (T - Z.of_N G - 2)) gs' end.
Local Close Scope Z_scope.
Definition lastB (b : ps) (gs : list N) : ps := match gs with [] => b | _ => pDp end.
Theorem fsRun_T gs : forall P rho D b k rho' D', InvB P rho D b -> fsRun P rho D b gs = Some (k, rho', D') ->
  InvB (P + length gs) rho' D' (lastB b gs) /\
  Z.of_N (3 * rho' - D' + bD (lastB b gs)) = tFold (Z.of_N (3 * rho - D + bD b)) gs /\ D' <= 3 * rho'.
Proof.
  induction gs as [|G gs IH]; intros P rho D b k rho' D' HI H; cbn [fsRun] in H.
  - injection H as <- <- <-. rewrite Nat.add_0_r. cbn [lastB tFold]. split; [exact HI|]. split; [reflexivity|].
    destruct HI as (w & Hok & _ & _ & Hv & Hs & _). pose proof (T_rel (w ++ [b])). lia.
  - destruct (fastStep8 P rho D b G) as [[[k1 rho2] D2]|] eqn:Ef; [|discriminate].
    destruct (fsRun (S P) rho2 D2 pDp gs) as [[[k2 rho3] D3]|] eqn:Er; [|discriminate].
    injection H as <- <- <-.
    destruct (fastStep8_T _ _ _ _ _ _ _ _ HI Ef) as (H1 & H2 & H3 & H4).
    destruct (fastStep8_ok P true rho D b G 0 k1 rho2 D2 HI Ef) as [_ HI2].
    destruct (IH _ _ _ _ _ _ _ HI2 Er) as (J1 & J2 & J3).
    cbn [length]. rewrite Nat.add_succ_r. replace (lastB b (G :: gs)) with (lastB pDp gs) by (destruct gs; reflexivity).
    split; [exact J1|]. split; [|exact J3].
    rewrite J2. cbn [tFold]. f_equal. cbn [bD]. rewrite N.add_0_r, H4. lia.
Qed.
Local Open Scope Z_scope.
Fixpoint regGaps (p0 m : nat) : list N :=
  match m with O => [] | S m' => (6 * LpN p0)%N :: regGaps (Nat.pred p0) m' end.
Lemma regGaps_length p0 m : length (regGaps p0 m) = m.
Proof. revert p0; induction m; intro p0; cbn; [reflexivity|]. rewrite IHm. reflexivity. Qed.
Fixpoint tSub (p0 m : nat) : Z :=
  match m with O => 0 | S m' => 2 * 4 ^ Z.of_nat (p0 + 1 + S m') + tSub (Nat.pred p0) m' end.
Lemma LpN_Z p : 6 * Z.of_N (LpN p) + 2 = 2 * 4 ^ Z.of_nat (S p).
Proof.
  pose proof (LpN_q p) as H. apply (f_equal Z.of_N) in H. rewrite N2Z.inj_add, N2Z.inj_mul, N2Z.inj_pow in H.
  rewrite nat_N_Z in H. change (Z.of_N 3) with 3%Z in H. change (Z.of_N 1) with 1%Z in H.
  change (Z.of_N 4) with 4%Z in H. lia.
Qed.
Theorem tFold_reg m : forall p0 T, (m <= S p0)%nat -> tFold T (regGaps p0 m) = 4 ^ Z.of_nat m * T - tSub p0 m.
Proof.
  induction m as [|m IH]; intros p0 T Hm; cbn [regGaps tFold tSub].
  - change (4 ^ Z.of_nat 0) with 1. lia.
  - rewrite IH by lia. rewrite N2Z.inj_mul. change (Z.of_N 6) with 6.
    assert (E : 6 * Z.of_N (LpN p0) = 2 * 4 ^ Z.of_nat (S p0) - 2) by (pose proof (LpN_Z p0); (clear - H;lia)).
    rewrite E.
    assert (E2 : 4 ^ Z.of_nat m * (4 * (2 * 4 ^ Z.of_nat (S p0))) = 2 * 4 ^ Z.of_nat (p0 + 1 + S m)).
    { replace (Z.of_nat (p0 + 1 + S m)) with (Z.of_nat m + (1 + Z.of_nat (S p0))) by lia.
      rewrite (Z.pow_add_r 4 (Z.of_nat m)) by lia. rewrite (Z.pow_add_r 4 1) by lia.
      replace (4 ^ 1) with 4 by reflexivity. ring. }
    assert (E3 : 4 ^ Z.of_nat (S m) = 4 * 4 ^ Z.of_nat m) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
    rewrite E3, <- E2. ring.
Qed.
Theorem tSub_closed m : forall p0, (m <= S p0)%nat -> 15 * tSub p0 m = 2 * 4 ^ Z.of_nat (p0 + 3 - m) * (16 ^ Z.of_nat m - 1).
Proof.
  induction m as [|m IH]; intros p0 Hm; cbn [tSub].
  - change (16 ^ Z.of_nat 0) with 1. lia.
  - destruct p0 as [|p0]; [assert (m = 0%nat) by lia; subst m; reflexivity|].
    rewrite Z.mul_add_distr_l, IH by lia.
    replace (Nat.pred (S p0) + 3 - m)%nat with (S p0 + 3 - S m)%nat by lia.
    replace (Z.of_nat (S p0 + 1 + S m)) with (Z.of_nat (S p0 + 3 - S m) + 2 * Z.of_nat m) by lia.
    rewrite (Z.pow_add_r 4 (Z.of_nat (S p0 + 3 - S m))) by lia. rewrite (Z.pow_mul_r 4 2) by lia.
    replace (4 ^ 2) with 16 by reflexivity.
    assert (E16 : 16 ^ Z.of_nat (S m) = 16 * 16 ^ Z.of_nat m) by (rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia; reflexivity).
    rewrite E16. ring.
Qed.
Definition tSubC (p0 m : nat) : Z := 2 * 4 ^ Z.of_nat (p0 + 3 - m) * ((16 ^ Z.of_nat m - 1) / 15).
Lemma tSubC_eq p0 m : (m <= S p0)%nat -> tSubC p0 m = tSub p0 m.
Proof.
  intro Hm. pose proof (tSub_closed m p0 Hm) as H. unfold tSubC.
  assert (D : (16 ^ Z.of_nat m - 1) mod 15 = 0).
  { clear. induction m as [|m IH]; [reflexivity|].
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (16 * 16 ^ Z.of_nat m - 1) with ((16 ^ Z.of_nat m - 1) + 15 * 16 ^ Z.of_nat m) by ring.
    rewrite Z.add_mod, IH, Z.mul_comm, Z.mod_mul by lia. reflexivity. }
  apply Z.mod_divide in D; [|lia]. destruct D as [q Hq]. rewrite Hq, Z.div_mul by lia.
  rewrite Hq in H. lia.
Qed.
Local Close Scope Z_scope.
Definition wordT (P : nat) (T : N) : list ps := lowW (T / 4) (Nat.pred P) ++ [pDp].
Theorem InvB_word P rho D : InvB P rho D pDp ->
  wordT P (3 * rho - D) = blkN P rho /\ valW (wordT P (3 * rho - D)) = rho /\ sD (wordT P (3 * rho - D)) = D /\
  rho < LpN P.
Proof.
  intros (w & Hok & Hn & Hl & Hv & Hs & _).
  pose proof (T_rel (w ++ [pDp])) as T1. rewrite Hv, Hs, Tv_snocDp in T1.
  assert (E : (3 * rho - D) / 4 = Tv w) by (replace (3 * rho - D) with (Tv w * 4) by lia; apply N.div_mul; lia).
  assert (Ew : wordT P (3 * rho - D) = w ++ [pDp]).
  { unfold wordT. rewrite E. rewrite <- Hl. cbn [Nat.pred]. f_equal.
    exact (lowW_eq (length w) [] w Hn eq_refl). }
  destruct (okW_blk _ Hok) as [Hlt Hb]. rewrite length_app in Hlt, Hb. cbn [length] in Hlt, Hb.
  rewrite Nat.add_1_r, Hl, Hv in Hlt, Hb.
  rewrite Ew. repeat split; auto.
Qed.
Definition regT (P : nat) (rho D : N) (b : ps) (p0 m : nat) : Z :=
  (4 ^ Z.of_nat m * Z.of_N (3 * rho - D + bD b) - tSubC p0 m)%Z.
Theorem regTrain_formula P rho D b p0 m k rho' D' : InvB P rho D b -> (1 <= m)%nat -> (m <= S p0)%nat ->
  fsRun P rho D b (regGaps p0 m) = Some (k, rho', D') ->
  Z.of_N (3 * rho' - D') = regT P rho D b p0 m /\
  InvB (P + m) rho' D' pDp /\
  wordT (P + m) (Z.to_N (regT P rho D b p0 m)) = blkN (P + m) rho' /\
  valW (wordT (P + m) (Z.to_N (regT P rho D b p0 m))) = rho' /\
  sD (wordT (P + m) (Z.to_N (regT P rho D b p0 m))) = D'.
Proof.
  intros HI Hm1 Hm H.
  destruct (fsRun_T _ _ _ _ _ _ _ _ HI H) as (J1 & J2 & _).
  rewrite regGaps_length in J1.
  replace (lastB b (regGaps p0 m)) with pDp in J1, J2 by (destruct m; [lia|reflexivity]).
  cbn [bD] in J2. rewrite N.add_0_r in J2.
  rewrite tFold_reg in J2 by exact Hm.
  assert (E : Z.of_N (3 * rho' - D') = regT P rho D b p0 m) by (unfold regT; rewrite tSubC_eq by exact Hm; exact J2).
  assert (E' : Z.to_N (regT P rho D b p0 m) = 3 * rho' - D') by (rewrite <- E; apply N2Z.id).
  rewrite E'. destruct (InvB_word _ _ _ J1) as (W1 & W2 & W3 & _).
  repeat split; assumption.
Qed.
End lin3r13_tlaw.
