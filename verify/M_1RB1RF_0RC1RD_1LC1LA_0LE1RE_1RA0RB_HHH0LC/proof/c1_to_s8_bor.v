(* 7 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e1b_to_e1b_sim8 r2_to_r6_sym r_to_t_count.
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
Local Open Scope N_scope.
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
    apply okW_crit; [exact (proj1 (proj1 (NF_app _ _) Hn)) | exact (okb_ok _ H3) | | exact H1].
    intro E. subst z. apply H2. reflexivity.
Qed.
Local Close Scope N_scope.
Definition critb (P : nat) (T D : N) : bool :=
  let h := N.to_nat (N.log2 (D + 7) / 2 + 1) in
  if Nat.leb P h then okb (lowW T P)
  else ((D + 7 <=? 4 ^ N.of_nat h)%N && negb ((T / 4 ^ N.of_nat h) mod 4 =? 3)%N && okb (lowW T h))%bool.
Lemma critb_ok W P : NF W -> length W = P -> critb P (Tv W) (sD W) = true -> okW W.
Proof. intros Hn Hl. exact (critbH_ok W P (N.to_nat (N.log2 (sD W + 7) / 2 + 1)) Hn Hl ltac:(lia)). Qed.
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
Definition patOK8 (T Q : N) (fuel : nat) : bool :=
  let t := ((T / Q) mod 4)%N in
  if ((t =? 2) || (t =? 3))%N%bool then true
  else if (t <=? 1)%N then match borrowC T (4 * Q) fuel with Some _ => true | None => false end
  else false.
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
(* one jump: W' is W after 2 LpN (S j) - d units; d = 1 when the digit that lends is odd *)
Definition moved (j : nat) (b : ps) (W W' : list ps) (d : N) : Prop :=
  NF W' /\ length W' = length W /\ (valW W' + 2 * LpN (S j) = valW W + d)%N /\
  (sD W' + dlt b + 1 = sD W + dlt (inc b) + 3 * d)%N /\ (cellsW W' + 2 = cellsW W + 3 * d)%N.
Definition decz (x : ps) : ps := match x with pB => pC | pC => pD | pA => pB | y => y end.
Definition odd1 (x : ps) : N := match x with pB => 0%N | _ => 1%N end.
Lemma moved_app u j b Y Z d : NF u -> moved j b Y Z d -> moved j b (u ++ Y) (u ++ Z) d.
Proof.
  intros Hu (H1 & H2 & H3 & H4 & H5). unfold moved. rewrite !length_app, !sD_app, !cellsW_app.
  pose proof (val_mid u _ _ H2). split; [apply NF_app; auto|]. repeat split; [lia|lia|lia|lia].
Qed.
Lemma dec_moved x v b : NF v -> (x = pA \/ x = pB) -> (b = pDp \/ b = pD) ->
  moved (length v) b (x :: v ++ [b]) (dec x :: v ++ [inc b]) 0.
Proof.
  intros Hv Hx Hb. pose proof (val_last v b (inc b)) as E. unfold moved. cbn [length valW sD cellsW].
  rewrite !sD_app, !cellsW_app, !length_app. cbn [length]. rewrite Nat.add_1_r. split.
  - constructor; [destruct Hx as [-> | ->]; reflexivity|]. apply NF_app. split; [exact Hv|]. repeat constructor. destruct Hb as [-> | ->]; reflexivity.
  - destruct Hx as [-> | ->]; destruct Hb as [-> | ->]; cbn [dec inc offp sD cellsW dlt ccl length] in E |- *; repeat split; lia.
Qed.
Lemma bor_moved z c x v b : NF v -> (z = pB \/ z = pC \/ z = pA) -> (x = pD \/ x = pC) -> (b = pDp \/ b = pD) ->
  moved (length v) b (z :: repeat pD c ++ x :: v ++ [b]) (decz z :: repeat pA c ++ incc x :: v ++ [inc b]) (odd1 z).
Proof.
  intros Hv Hz Hx Hb. pose proof (val_last v b (inc b)) as E.
  pose proof (val_rep c (x :: v ++ [b]) (incc x :: v ++ [inc b]) ltac:(cbn; rewrite !length_app; reflexivity)) as R.
  pose proof (LpN_S (S (length v))) as L. unfold moved. split.
  - constructor; [destruct Hz as [-> | [-> | ->]]; reflexivity|]. apply NF_app. split; [apply Forall_forall; intros y Hy; apply repeat_spec in Hy; subst; reflexivity|].
    constructor; [destruct Hx as [-> | ->]; reflexivity|]. apply NF_app. split; [exact Hv|]. repeat constructor. destruct Hb as [-> | ->]; reflexivity.
  - cbn [length valW sD cellsW app] in *. rewrite !length_app, !sD_app, !cellsW_app, !repeat_length, !sD_rep, !cellsW_rep in *.
    cbn [length valW sD cellsW app] in *. rewrite !length_app, !sD_app, !cellsW_app, !Nat.add_1_r in *.
    destruct Hz as [-> | [-> | ->]]; destruct Hx as [-> | ->]; destruct Hb as [-> | ->];
      cbn [decz incc inc offp sD cellsW dlt ccl odd1 length] in *; repeat split; lia.
Qed.
(* the digit at j + 1 lends itself *)
Lemma jump_dec w b j : NF w -> (b = pDp \/ b = pD) -> let t := ((Tv (w ++ [b]) / 4 ^ N.of_nat (S (S j))) mod 4)%N in (t = 2 \/ t = 3)%N ->
  exists W', moved j b (w ++ [b]) W' 0.
Proof.
  intros Hn Hb t Ht. set (W := w ++ [b]) in *.
  destruct (Nat.lt_ge_cases (S j) (length W)) as [Hj|Hj]; [|unfold t in Ht; rewrite Tv_digit_high in Ht by lia; lia].
  destruct (split_at W (S j) Hj) as (u & x & v' & EW & Hv').
  assert (Et : t = tdg x) by (unfold t; rewrite EW, <- Hv', Tv_digit; reflexivity).
  destruct (app_last_split u x v' w b (eq_sym EW) ltac:(intros ->; discriminate)) as (v & -> & Ew).
  rewrite length_app in Hv'. cbn [length] in Hv'. rewrite Ew in Hn. apply NF_app in Hn as [Hu Hn]. inversion Hn as [|? ? Hx Hv]; subst x0 l.
  rewrite EW. replace j with (length v) by lia. eexists. apply moved_app; [exact Hu|]. apply dec_moved; [exact Hv| |exact Hb].
  destruct x; cbn in Et, Hx; try discriminate; auto; lia.
Qed.
(* the digit at j + 1 is small: the first digit above it that is not zero lends, the zeros between turn full *)
Lemma jump_bor w b j c : NF w -> (b = pDp \/ b = pD) -> let T := Tv (w ++ [b]) in let z := ((T / 4 ^ N.of_nat (c + S (S (S j)))) mod 4)%N in
  ((T / 4 ^ N.of_nat (S (S j))) mod 4 <= 1)%N -> (z <> 0)%N -> (forall k, (k < c)%nat -> ((T / 4 ^ N.of_nat (k + S (S (S j)))) mod 4 = 0)%N) ->
  exists W', moved j b (w ++ [b]) W' (odd1 (pairOf z)).
Proof.
  intros Hn Hb T z Ht Hz H0. set (t := ((T / 4 ^ N.of_nat (S (S j))) mod 4)%N) in Ht. set (p := S (S j)) in *.
  assert (Hh : (S (c + p) <= S (length w))%nat).
  { destruct (Nat.le_gt_cases (S (c + p)) (S (length w))) as [|Hc]; [assumption|].
    destruct Hz. apply Tv_digit_high. rewrite length_app. cbn. lia. }
  destruct (lowW_split w b (S (c + p)) Hn ltac:(destruct Hb as [-> | ->]; reflexivity) Hh) as [u Eu]. fold T in Eu.
  cbn [lowW] in Eu. rewrite lowW_zeros in Eu by (intros k Hk; rewrite plus_n_Sm; exact (H0 k Hk)).
  rewrite plus_n_Sm in Eu. fold z in Eu. unfold p in Eu. rewrite (lowW_S T (S j)) in Eu. fold t in Eu.
  pose proof (lowW_length T (S j)) as Hl.
  destruct (exists_last (l := lowW T (S j)) ltac:(intro E; rewrite E in Hl; discriminate)) as (v & y & Ev).
  rewrite Ev in Eu, Hl. rewrite length_app in Hl. cbn [length] in Hl.
  assert (Eu' : w ++ [pD] = (u ++ pairOf z :: repeat pD c ++ pairOf t :: v) ++ [y]) by (rewrite Eu; repeat (rewrite <- !app_assoc; cbn [app]); reflexivity).
  apply app_inj_tail in Eu' as [Ew _]. rewrite Ew in Hn |- *. apply NF_app in Hn as [Hu Hn]. apply Forall_inv_tail in Hn. apply NF_app in Hn as [_ Hn]. apply Forall_inv_tail in Hn.
  repeat (rewrite <- !app_assoc; cbn [app]). replace j with (length v) by (clear - Hl; lia).
  eexists. apply moved_app; [exact Hu|]. apply bor_moved; [assumption| | |exact Hb].
  - pose proof (N.mod_lt (T / 4 ^ N.of_nat (c + S p)) 4 ltac:(discriminate)) as B. fold z in B. unfold pairOf.
    destruct (N.eqb_spec z 0); [contradiction|]. destruct (z =? 1)%N; [auto|]. destruct (z =? 2)%N; auto.
  - unfold pairOf. destruct (N.eqb_spec t 0); [auto|]. destruct (N.eqb_spec t 1); [auto|lia].
Qed.
Lemma jump_out P rho D b j Lj d : InvB P rho D b -> Lj = LpN (S j) ->
  (forall w, NF w -> (b = pDp \/ b = pD) -> Tv (w ++ [b]) = (3 * rho - D)%N -> (3 * Lj + 1 = 4 ^ N.of_nat (S (S j)))%N -> exists W', moved j b (w ++ [b]) W' d) ->
  exists W W', okW W /\ length W = P /\ valW W = rho /\ NF W' /\ length W' = P /\ (valW W' + 2 * Lj = rho + d)%N /\
    sD W' = (Dnext b D + 3 * d)%N /\ (cellsW W' + 2 = cellsW W + 3 * d)%N.
Proof.
  intros (w & Hok & Hn & Hl & Hv & Hs & Hb) -> K. pose proof (T_rel (w ++ [b])) as ET. rewrite Hv, Hs in ET.
  destruct (K w Hn Hb ltac:(lia) (lin3e0_fastphi.LpN_q (S j))) as (W' & H1 & H2 & H3 & H4 & H5).
  exists (w ++ [b]), W'. pose proof (sD_suffix w [b]) as S1. rewrite length_app in *. cbn [length sD] in *. rewrite Hv in H3. rewrite Hs in H4, S1.
  repeat split; try assumption; try lia. destruct Hb as [-> | ->]; cbn [Dnext inc dlt] in *; lia.
Qed.
Lemma jump_core8 P rho D b j Lj fuel : InvB P rho D b -> Lj = LpN (S j) -> patOK8 (3 * rho - D)%N (3 * Lj + 1)%N fuel = true ->
  exists W W', okW W /\ length W = P /\ valW W = rho /\ NF W' /\ length W' = P /\ (valW W' + 2 * Lj = rho)%N /\
    sD W' = Dnext b D /\ (cellsW W' + 2 = cellsW W)%N.
Proof.
  intros HI EL Hp. destruct (jump_out P rho D b j Lj 0 HI EL) as (W & W' & H).
  - intros w Hn Hb ET EQ. rewrite <- ET, EQ in Hp. unfold patOK8 in Hp.
    destruct (_ || _)%bool eqn:Ht in Hp; [apply (jump_dec w b j Hn Hb); apply orb_prop in Ht as [Ht|Ht]; apply N.eqb_eq in Ht; auto|].
    destruct (_ <=? 1)%N eqn:Ht1 in Hp; [|discriminate]. rewrite <- pow4_S in Hp. destruct (borrowC _ _ fuel) as [c|] eqn:Ec in Hp; [|discriminate].
    destruct (borrowC_spec _ _ _ _ Ec) as [H2 H0]. pose proof (jump_bor w b j c Hn Hb (proj1 (N.leb_le _ _) Ht1)) as J. rewrite H2 in J. exact (J ltac:(discriminate) H0).
  - change (3 * 0)%N with 0%N in H. rewrite !N.add_0_r in H. exists W, W'. exact H.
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
  destruct (jump_core8 P rho D b j Lj 64 HI EL Hp) as (W & W' & Hok & HlW & HvW & HnW' & HlW' & HvW' & EsD & EcW).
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
  let k1 := jumpIndex fu P s G (N.of_nat c0) in
    let Dk := phiOW P (s - k1) in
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
    else None.
Lemma slowStep_ok fu fc P s G H st G' : slowStep fu fc P s G H = Some (st, G') -> stepb P s G H st = Some G'.
Proof.
  unfold slowStep.
  cbv zeta. set (k1 := jumpIndex fu P s G (N.of_nat (cellsD (phiOW P s)))).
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
  let k1 := jumpIndex fu P s G (N.of_nat c0) in
    let Dk := phiOW P (s - k1) in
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
    else None.
Lemma finalStep_ok fu fc P s G fin r : finalStep fu fc P s G = Some (fin, r) -> finalb P s G fin = Some r.
Proof.
  unfold finalStep.
  cbv zeta. set (k1 := jumpIndex fu P s G (N.of_nat (cellsD (phiOW P s)))).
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
End lin3s7_child.

Module lin3c1_cchild.
Import lin3s7_child.
Lemma divmod4_shift T e : ((T / 2 ^ e) mod 4 = N.land (N.shiftr T e) 3)%N.
Proof.
  rewrite N.shiftr_div_pow2. change 3%N with (N.ones 2). rewrite N.land_ones. reflexivity.
Qed.
Fixpoint borrowC2 (T e : N) (fuel : nat) : option nat :=
  match fuel with
  | O => None
  | S f => let d := N.land (N.shiftr T e) 3 in
           if (d =? 0)%N then option_map S (borrowC2 T (e + 2) f) else if (d =? 2)%N then Some O else None
  end.
Lemma borrowC2_eq fuel : forall T e, borrowC2 T e fuel = borrowC T (2 ^ e) fuel.
Proof.
  induction fuel as [|f IH]; intros T e; [reflexivity|]. cbn [borrowC2 borrowC].
  rewrite divmod4_shift. replace (4 * 2 ^ e)%N with (2 ^ (e + 2))%N
    by (rewrite N.pow_add_r; change (2 ^ 2)%N with 4%N; lia).
  rewrite IH. reflexivity.
Qed.
Definition patOK3 (T e : N) : bool :=
  let t := N.land (N.shiftr T e) 3 in
  if ((t =? 2) || (t =? 3))%N%bool then true
  else if (t <=? 1)%N then match borrowC2 T (e + 2) 64 with Some _ => true | None => false end
  else false.
Lemma patOK3_eq T e : patOK3 T e = patOK T (2 ^ e).
Proof.
  unfold patOK3, patOK. rewrite divmod4_shift.
  replace (4 * 2 ^ e)%N with (2 ^ (e + 2))%N by (rewrite N.pow_add_r; change (2 ^ 2)%N with 4%N; lia).
  rewrite borrowC2_eq. reflexivity.
Qed.
Lemma isP4_pow G Lj : isP4 G = Some Lj -> (3 * Lj + 1 = 2 ^ N.log2 (3 * Lj + 1))%N.
Proof.
  unfold isP4. intro H.
  destruct ((G =? 6 * (G / 6))%N && N.even (N.log2 (3 * (G / 6) + 1)) && (4 <=? N.log2 (3 * (G / 6) + 1))%N &&
            (3 * (G / 6) + 1 =? 2 ^ N.log2 (3 * (G / 6) + 1))%N)%bool eqn:E; [|discriminate].
  injection H as <-. apply andb_prop in E as [_ E]. apply N.eqb_eq in E. exact E.
Qed.
End lin3c1_cchild.

Module lin3s5_vdesc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3s3_vdesc.
Theorem fstepV p s n G l0 r Y' T' c : 1 <= p -> s <= 2 * Lp (S p) ->
  roundT (XV p (2 * Lp p - 1)) (TV p (2 * Lp p - 1)) = Some (Y', T', c) ->
  usedF (FVO (S p)) s s + usedEnd (FVO (S p)) + c <= G ->
  cfgR l0 n (XV (S p) s) (tc (TV (S p) s) *> [S0]^^G *> r) -[tm]->*
  cfgR (ls l0 [2; 6 + 3 * s + n]) 2 (XV p (2 * Lp p - 2))
       (tc (TV p (2 * Lp p - 2)) *> [S0]^^(G - (usedF (FVO (S p)) s s + usedEnd (FVO (S p)) + c)) *> r).
Proof.
  intros Hp Hs HR HG.
  assert (HF : famOK (FVO (S p))) by (cbn; lia).
  pose proof (Lp_ge5 p Hp) as H5.
  destruct (conjVO p (2 * Lp p - 1) Hp ltac:(lia)) as [c0 Hc].
  replace (2 * Lp p - 1 - 1) with (2 * Lp p - 2) in Hc by lia.
  fold (XV p (2 * Lp p - 1)) in Hc. fold (TV p (2 * Lp p - 1)) in Hc.
  rewrite HR in Hc. injection Hc as EY ET Ec. subst c0.
  set (b := usedF (FVO (S p)) s s + usedEnd (FVO (S p)) + c) in *.
  set (g := G - b).
  assert (EG : G = usedF (FVO (S p)) s s + usedEnd (FVO (S p)) + (c + g)) by (unfold g, b in *; lia).
  rewrite EG.
  destruct (phi_life_end (FVO (S p)) s (c + g) l0 n r HF ltac:(cbn [maxS]; exact Hs)) as (t1 & _ & H1).
  cbn [phiF] in H1.
  destruct (vshed_out_split p Hp) as (Y & HY1 & HY2 & HY3).
  rewrite <- HY2, <- HY3 in HR.
  pose proof (shedT_sound l0 (3 * S s + n) Y _ _ _ c ([S0]^^g *> r) HR) as H2.
  eapply evstep_trans; [apply (without_counter _ _ _ _ H1)|].
  rewrite zeros_add, HY1. apply progress_evstep in H2.
  rewrite lin3d26_debris.shed_base_ls in H2.
  replace (3 + (3 * S s + n)) with (6 + 3 * s + n) in H2 by lia.
  rewrite EY, ET in H2.
  replace (G - b) with g by reflexivity. exact H2.
Qed.
Definition usedWQ (F : fam) (s k : N) : N :=
  (3 * k + N.of_nat (lin3s5_absorb.cellsQ (lin3e1b_fastphi2.phiFNW2 F (s - k))) -
   N.of_nat (lin3s5_absorb.cellsQ (lin3e1b_fastphi2.phiFNW2 F s)))%N.
Lemma usedWQ_eq F s k : usedWQ F s k = lin3m3_child.usedW F s k.
Proof. unfold usedWQ, lin3m3_child.usedW. rewrite !lin3s5_absorb.cellsQ_eq. reflexivity. Qed.
End lin3s5_vdesc.

Module lin3c1_cfast2.
Import lin3t_round lin3b1_jump.
Lemma phiONW2_phiON P s : lin3e1b_fastphi2.phiONW2 P s = phiON P s.
Proof.
  unfold lin3e1b_fastphi2.phiONW2, phiON. rewrite !lin3e1b_fastphi2.blkW2_eq, !lin3e0_fastphi.blkW_fast,
    !lin3e0_fastphi.LpF_eq. reflexivity.
Qed.
End lin3c1_cfast2.

Module lin3s6_fdesc.
Import lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc.
Definition usedEndF6 (q : nat) (T : tailT) : nat :=
  cdiff (enc (phiOF q 0)) T
        (enc (1 :: 0 :: dg (lin3e1b_fastphi2.blkW2 q (lin3e0_fastphi.LpF q - 1)) ++ [0])%nat) T.
Lemma usedEndF6_eq q T : usedEndF6 q T = usedEndF q T.
Proof. unfold usedEndF6, usedEndF. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
Definition flevel6 (q : nat) (T : tailT) (s G : N) : option N :=
  match roundT (enc (phiOF (q - 1) (2 * lin3e0_fastphi.LpF (q - 1) - 1))) T with
  | Some (_, _, c) =>
    let b := (lin3s5_vdesc.usedWQ (FO q T) s s + N.of_nat (usedEndF6 q T) + N.of_nat c)%N in
    if (b <=? G)%N then Some b else None
  | None => None
  end.
End lin3s6_fdesc.

Module lin3s9_fresh.
Import lin3t_round lin3k_phi lin3b1_jump lin3s3_fdesc lin3s7_blk lin3s7_cells.
Local Open Scope N_scope.
Lemma LpN_le_S p : LpN p <= LpN (S p).
Proof. rewrite LpN_S. lia. Qed.
Lemma LpN_mono j : forall p, LpN p <= LpN (j + p)%nat.
Proof.
  induction j as [|j IH]; intro p; [cbn; lia|].
  replace (S j + p)%nat with (S (j + p)) by lia. specialize (IH p). pose proof (LpN_le_S (j + p)). lia.
Qed.
Lemma blk_top1 p k : k + 1 <= LpN p -> blkN (S p) (LpN (S p) - k) = pA :: blkN p (LpN p - (k + 1)).
Proof.
  intro H. cbn [blkN]. rewrite LpN_S.
  repeat match goal with
  | |- context [N.eqb ?a ?b] => destruct (N.eqb_spec a b); try lia
  | |- context [N.leb ?a ?b] => destruct (N.leb_spec a b); try lia
  end.
  f_equal. f_equal. lia.
Qed.
Theorem blk_top j : forall p k, k + N.of_nat j <= LpN p ->
  blkN (j + p) (LpN (j + p) - k) = repeat pA j ++ blkN p (LpN p - (k + N.of_nat j)).
Proof.
  induction j as [|j IH]; intros p k H.
  - cbn [repeat app Nat.add]. f_equal. lia.
  - replace (S j + p)%nat with (S (j + p)) by lia.
    pose proof (LpN_mono j p).
    rewrite blk_top1 by lia. rewrite (IH p (k + 1)) by lia.
    cbn [repeat app]. f_equal. f_equal. f_equal. lia.
Qed.
Lemma cellsW_top j w : cellsW (repeat pA j ++ w) = N.of_nat j + cellsW w.
Proof. rewrite cellsW_app, cellsW_rep. cbn [ccl]. lia. Qed.
Lemma usedEnd0 q T : lin3s6_fdesc.usedEndF6 q T = 0%nat.
Proof.
  unfold lin3s6_fdesc.usedEndF6, cdiff, phiOF, lin3e1b_fastphi2.phiONW2.
  rewrite N.eqb_refl. cbn [enc]. rewrite !rl_app. cbn [dt repeat app rl rtl]. lia.
Qed.
Lemma cellsW_le w : cellsW w <= 3 * N.of_nat (length w).
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [cellsW length]. destruct x; cbn [ccl]; lia. Qed.
Lemma LpN_ge p : N.of_nat p + 1 <= LpN p.
Proof. induction p as [|p IH]; [cbn; lia|]. rewrite LpN_S. lia. Qed.
Definition sF (q : nat) : N := 2 * LpN q - 2.
Lemma cellsD_cons d D : lin3s5_child.cellsD (d :: D) = (d + 3 + lin3s5_child.cellsD D)%nat.
Proof. reflexivity. Qed.
Theorem usedWQ_fresh q T : (1 <= q)%nat ->
  lin3s5_vdesc.usedWQ (FO q T) (sF q) (sF q) + cellsW (blkN q (LpN q - 3))
  = 3 * sF q + 2 + cellsW (blkN q (LpN q - 1)).
Proof.
  intro Hq. destruct q as [|p]; [lia|].
  assert (H5 : 5 <= LpN (S p)) by (rewrite LpN_S; pose proof (LpN_pos p); lia).
  unfold lin3s5_vdesc.usedWQ, lin3s5_absorb.cellsQ. cbn [lin3e1b_fastphi2.phiFNW2 fst snd].
  replace (sF (S p) - sF (S p)) with 0 by lia.
  unfold lin3e1b_fastphi2.phiONW2. rewrite N.eqb_refl.
  rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec (sF (S p)) 0) as [E|_]; [unfold sF in E; lia|].
  destruct (N.leb_spec (sF (S p)) (LpN (S p))) as [E|_]; [unfold sF in E; lia|].
  replace (sF (S p) - LpN (S p) - 1) with (LpN (S p) - 3) by (unfold sF; lia).
  rewrite !lin3e1b_fastphi2.blkW2_eq, !lin3e0_fastphi.blkW_fast, !blkFast_eq.
  rewrite !cellsD_cons, !lin3s7_cells.cellsD_app, !cellsD_cons.
  pose proof (lin3s7_cells.cellsD_dg (blkN (S p) (LpN (S p) - 1))) as E1.
  pose proof (lin3s7_cells.cellsD_dg (blkN (S p) (LpN (S p) - 3))) as E2.
  rewrite !blkN_length in E1, E2. cbn [lin3s5_child.cellsD] in *.
  pose proof (cellsW_le (blkN (S p) (LpN (S p) - 3))) as E3. rewrite blkN_length in E3.
  pose proof (LpN_ge (S p)). unfold sF. lia.
Qed.
Lemma rnd_top_end j w : snd (rnd (repeat pA j ++ w)) = snd (rnd w).
Proof.
  induction j as [|j IH]; [reflexivity|]. cbn [repeat app].
  rewrite rnd_cons by discriminate. cbn [snd]. exact IH.
Qed.
Theorem round_fresh q T : (T = tE \/ T = t1) -> (1 <= q)%nat ->
  exists Y T', roundT (enc (phiOF q (2 * lin3e0_fastphi.LpF q - 1))) T =
               Some (Y, T', if snd (rnd (blkN q (LpN q - 2))) then 4%nat else 0%nat).
Proof.
  intros HT Hq. destruct q as [|p]; [lia|].
  assert (H5 : 5 <= LpN (S p)) by (rewrite LpN_S; pose proof (LpN_pos p); lia).
  unfold phiOF, lin3e1b_fastphi2.phiONW2. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec (2 * LpN (S p) - 1) 0) as [E|_]; [lia|].
  destruct (N.leb_spec (2 * LpN (S p) - 1) (LpN (S p))) as [E|_]; [lia|].
  replace (2 * LpN (S p) - 1 - LpN (S p) - 1) with (LpN (S p) - 2) by lia.
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast, blkFast_eq.
  pose proof (bridge [0%nat] (blkN (S p) (LpN (S p) - 2)) T ltac:(repeat constructor) HT) as B.
  cbn [app] in B. rewrite B.
  destruct (rnd (blkN (S p) (LpN (S p) - 2))) as [[w' c] e]. cbn [snd]. eauto.
Qed.
Local Close Scope N_scope.
Fixpoint findp (fuel p q : nat) : option nat :=
  match fuel with
  | O => None
  | S f => if Nat.ltb p q then
             if N.leb (N.of_nat (3 + (q - p))) (LpN p) then Some p else findp f (S p) q
           else None
  end.
Lemma findp_spec fuel : forall p q p', findp fuel p q = Some p' ->
  (p <= p')%nat /\ (p' < q)%nat /\ (N.of_nat (3 + (q - p')) <= LpN p')%N.
Proof.
  induction fuel as [|f IH]; intros p q p' H; cbn [findp] in H; [discriminate|].
  destruct (Nat.ltb_spec p q); [|discriminate].
  destruct (N.leb_spec (N.of_nat (3 + (q - p))) (LpN p)).
  - injection H as <-. split; [lia|]. split; assumption.
  - destruct (IH _ _ _ H) as (G1 & G2 & G3). split; [lia|]. split; assumption.
Qed.
Local Open Scope N_scope.
Definition freshB (q p : nat) : N :=
  let j := N.of_nat (q - p) in
  let lp := LpN p in
  let cA := j + cellsW (blkN p (lp - (1 + j))) in
  let cB := j + cellsW (blkN p (lp - (3 + j))) in
  let c := if snd (rnd (blkN p (lp - (2 + (j - 1))))) then 4 else 0 in
  (N.shiftl 1 (N.of_nat (2 * q + 3)) - 6 + cA - cB + c).
Lemma shiftl_LpN q : N.shiftl 1 (N.of_nat (2 * q + 3)) = 6 * LpN q + 2.
Proof.
  rewrite N.shiftl_1_l. induction q as [|q IH]; [reflexivity|].
  rewrite LpN_S. replace (N.of_nat (2 * S q + 3)) with (N.of_nat (2 * q + 3) + 2) by lia.
  rewrite N.pow_add_r. lia.
Qed.
Theorem freshB_eq q T p G : (T = tE \/ T = t1) -> findp 64 1 q = Some p ->
  lin3s6_fdesc.flevel6 q T (sF q) G = (if freshB q p <=? G then Some (freshB q p) else None).
Proof.
  intros HT Hp. destruct (findp_spec 64 1 q p Hp) as (Hp1 & Hpq & HL).
  unfold lin3s6_fdesc.flevel6.
  destruct (round_fresh (q - 1) T HT ltac:(lia)) as (Y & T' & ER). rewrite ER.
  rewrite usedEnd0. pose proof (usedWQ_fresh q T ltac:(lia)) as EU.
  assert (Eq : q = ((q - p) + p)%nat) by lia.
  assert (Eq1 : (q - 1)%nat = ((q - 1 - p) + p)%nat) by lia.
  pose proof (blk_top (q - p) p 1 ltac:(lia)) as EA.
  pose proof (blk_top (q - p) p 3 ltac:(lia)) as EB.
  pose proof (blk_top (q - 1 - p) p 2 ltac:(lia)) as EC.
  rewrite <- Eq in EA, EB. rewrite <- Eq1 in EC.
  rewrite EA, EB, !cellsW_top in EU. rewrite EC, rnd_top_end.
  assert (EF : freshB q p = lin3s5_vdesc.usedWQ (FO q T) (sF q) (sF q) + N.of_nat 0 +
                N.of_nat (if snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p))))) then 4 else 0)).
  { unfold freshB. rewrite shiftl_LpN.
    replace (2 + (N.of_nat (q - p) - 1)) with (2 + N.of_nat (q - 1 - p)) by lia.
    replace (1 + N.of_nat (q - p)) with (N.of_nat (q - p) + 1) in * by lia.
    replace (3 + N.of_nat (q - p)) with (N.of_nat (q - p) + 3) in * by lia.
    replace (1 + N.of_nat (q - p)) with (N.of_nat (q - p) + 1) by lia.
    unfold sF in *. pose proof (LpN_pos q).
    change (N.of_nat 0) with 0. change (N.of_nat 4) with 4.
    destruct (snd (rnd (blkN p (LpN p - (2 + N.of_nat (q - 1 - p)))))); [change (N.of_nat 4) with 4 | change (N.of_nat 0) with 0]; lia. }
  replace (N.of_nat (q - 1 - p) + 2) with (2 + N.of_nat (q - 1 - p)) by lia.
  rewrite <- EF. reflexivity.
Qed.
Lemma tail_or T : (tail_eqb T tE || tail_eqb T t1)%bool = true -> T = tE \/ T = t1.
Proof. intro E. apply orb_prop in E as [E|E]; apply tail_eqb_eq in E; [left|right]; exact E. Qed.
End lin3s9_fresh.

Module lin3s8_bor.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3m3_child lin3s5_child lin3s7_blk lin3s7_cells
 lin3s7_child List Arith Lia ZArith NArith Bool ListNotations.
Local Open Scope N_scope.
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
Lemma jump_coreZ P rho D b j Lj c fuel : InvB P rho D b -> Lj = LpN (S j) ->
  ((3 * rho - D) / (3 * Lj + 1)) mod 4 <= 1 ->
  borrowZ (3 * rho - D) (4 * (3 * Lj + 1)) fuel = Some c ->
  exists W W', okW W /\ length W = P /\ valW W = rho /\ NF W' /\ length W' = P /\
    valW W' + 2 * Lj = rho + 1 /\ sD W' = Dnext b D + 3 /\ cellsW W' = cellsW W + 1.
Proof.
  intros HI EL Ht Ec. destruct (jump_out P rho D b j Lj 1 HI EL) as (W & W' & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
  - intros w Hn Hb ET EQ. rewrite <- ET, EQ in Ht, Ec. rewrite <- pow4_S in Ec. destruct (borrowZ_spec _ _ _ _ Ec) as [Hz H0].
    pose proof (jump_bor w b j c Hn Hb Ht) as J. destruct Hz as [Hz|Hz]; rewrite Hz in J; exact (J ltac:(discriminate) H0).
  - exists W, W'. repeat split; try assumption. lia.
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
Definition critb8 (P : nat) (T D : N) : bool :=
  let h := N.to_nat (N.log2 (D + 7) / 2 + 1) in
  (critbH P T D h || critbH P T D (S h) || critbH P T D (S (S h)) || critbH P T D (S (S (S h))))%bool.
Lemma critb8_ok W P : NF W -> length W = P -> critb8 P (Tv W) (sD W) = true -> okW W.
Proof.
  intros Hn Hl. unfold critb8.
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
Fixpoint gU (k m : nat) (acc : list N) : list N :=
  match k with O => acc | S k' => gU k' (S m) ((N.shiftl 1 (N.of_nat (2 * S m + 3)) - 2) :: acc) end.
Definition gapsC (q : nat) : list N := gU q 0 [].
Lemma gU_eq k : forall m, gU k m (gapsN m) = gapsN (m + k).
Proof.
  induction k as [|k IH]; intro m; cbn [gU]; [rewrite Nat.add_0_r; reflexivity|].
  replace (m + S k)%nat with (S m + k)%nat by lia. rewrite <- IH. f_equal.
  unfold gapsN. rewrite seq_S, rev_app_distr. cbn [rev app map].
  rewrite lin3s9_fresh.shiftl_LpN. replace (1 + m)%nat with (S m) by lia. f_equal. lia.
Qed.
Lemma gapsC_eq q : gapsC q = gapsN q.
Proof. unfold gapsC. exact (gU_eq q 0). Qed.
Fixpoint chainF8 (fu fc : nat) (P : nat) (s G : N) (f : option fstate) (Hs : list N) (acc : N) {struct Hs}
  : option ((nat * N * nat) * N) :=
  match Hs with
  | H :: Hs' =>
    match fastOf8 P f G with
    | Some (k1, (LP2, xm, rho2, D2, b2)) =>
      chainF8 fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs' (acc + 3 * k1)
    | None =>
      match slowStep fu fc P s G H with
      | Some (st, G') =>
        let '(_, _, _, P2, s2) := st in chainF8 fu fc P2 s2 G' (anaS P2 s2) Hs' (acc + stepIncN st)
      | None => None
      end
    end
  | [] =>
    match finalStep fu fc P s G with
    | Some (fin, r) => Some (r, acc + stepIncN fin)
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
Theorem chainF8_sound fu fc Hs : forall P s G f acc r i,
  FInv P s f -> chainF8 fu fc P s G f Hs acc = Some (r, i) ->
  exists cs fin, chainb P s G Hs cs fin = Some r /\ acc + chainIncN cs fin = i.
Proof.
  induction Hs as [|H Hs IH]; intros P s G f acc r i HF Hc; cbn [chainF8] in Hc.
  - destruct (finalStep fu fc P s G) as [[fin r']|] eqn:Ef; [|discriminate]. injection Hc as <- <-.
    exists (@nil step), fin. split; [cbn [chainb]; exact (finalStep_ok _ _ _ _ _ _ _ Ef) | reflexivity].
  - destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|] eqn:EF.
    + destruct (fastOf8_ok P s f G k1 LP2 xm rho2 D2 b2 H HF EF) as [Hst HF2].
      destruct (IH _ _ _ _ _ _ _ HF2 Hc) as (cs & fin & Hcb & Hi).
      exists ((k1, 2%nat, 0%nat, S P, sOf xm LP2 rho2) :: cs), fin. split.
      * cbn [chainb]. rewrite Hst. exact Hcb.
      * change (chainIncN (_ :: cs) fin) with (3 * N.of_nat 0 + 3 * k1 + chainIncN cs fin)%N.
        lia.
    + destruct (slowStep fu fc P s G H) as [[st G']|] eqn:ES; [|discriminate].
      destruct st as [[[[k1 gc] k2] P2] s2].
      destruct (IH _ _ _ _ _ _ _ (anaS_ok P2 s2) Hc) as (cs & fin & Hcb & Hi).
      exists ((k1, gc, k2, P2, s2) :: cs), fin. split.
      * cbn [chainb]. rewrite (slowStep_ok _ _ _ _ _ _ _ _ ES). exact Hcb.
      * change (chainIncN (_ :: cs) fin) with (stepIncN (k1, gc, k2, P2, s2) + chainIncN cs fin)%N.
        rewrite N.add_assoc. exact Hi.
Qed.
Definition childRun8 (fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHead fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainF8 fu fc P0 s0 G0 (anaS P0 s0) (gapsC (P - 1) ++ [6%N]) 0 with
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
  rewrite gapsC_eq.
  destruct (chainF8 fu fc P0 s0 G0 (anaS P0 s0) (gapsN (P - 1) ++ [6%N]) 0) as [[[[P' s'] uf] i]|] eqn:EC;
    [|discriminate].
  intro H. destruct (chainF8_sound _ _ _ _ _ _ _ _ _ _ (anaS_ok P0 s0) EC) as (cs & fin & Hcb & Hi).
  exists (k1, gc, kr, P0, s0, cs, fin). apply childChk_split. rewrite EH, Hcb. rewrite <- H.
  unfold incOf. rewrite N.add_0_l in Hi. rewrite Hi. reflexivity.
Qed.
Local Close Scope N_scope.
End lin3s8_bor.
