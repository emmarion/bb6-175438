(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand d25_to_s5_absorb e0_to_e0_fastphi e1b_to_e1b_sim8 r2_to_r6_sym r_to_t_count.
From L3 Require lin3z09_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s7_child.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3s5_child lin3s7_blk lin3s7_cells List Arith
 Lia ZArith NArith Bool ListNotations.
Definition bD (b : ps) : N := match b with pD => 4 | _ => 0 end.
Definition isDDp (b : ps) : bool := match b with pDp | pD => true | _ => false end.
Definition Dnext (b : ps) (D : N) : N := match b with pDp => (D + 2)%N | _ => (D - 2)%N end.
Local Open Scope N_scope.
(* One low part serves all widths.  The last two bits are zero and
   the next j pairs of bits spell out the last j base-four digits.
   Space above those digits protects the unread prefix. *)
Definition lowPart (j : nat) (T : N) := N.land T (N.ones (2 * N.of_nat (S j))).
Definition fits (j : nat) (T D : N) :=
  let u := lowPart j T in
  (u + D + 7 <=? 4 ^ N.of_nat (S j)) && okb (lin3z09_word.lowDigits u j).
Lemma lowPart_mod j T : lowPart j T = T mod 4 ^ N.of_nat (S j).
Proof. unfold lowPart. rewrite N.land_ones, N.pow_mul_r. reflexivity. Qed.
Lemma lowPart_Tv u v : lowPart (length v) (Tv (u ++ v)) = Tv v.
Proof.
  rewrite lowPart_mod, Tv_app. destruct (Tv_div4 u) as [k ->].
  replace (4 ^ N.of_nat (length v) * (4 * k)) with (k * 4 ^ N.of_nat (S (length v)))
    by (rewrite pow4_S; ring).
  rewrite N.add_comm, N.Div0.mod_add. apply N.mod_small. pose proof (Tv_bnd v). lia.
Qed.
Lemma fits_ok j W : NF W -> fits j (Tv W) (sD W) = true -> okW W.
Proof.
  intro Hn. unfold fits. cbv zeta. rewrite lin3z09_word.lowDigits_eq.
  destruct (Nat.le_gt_cases j (length W)) as [H|H].
  - set (u := firstn (length W - j) W). set (v := skipn (length W - j) W).
    assert (E : W = u ++ v) by (symmetry; apply firstn_skipn).
    assert (V : length v = j) by (unfold v; rewrite skipn_length; lia).
    rewrite E in Hn |- *. apply NF_app in Hn as [Hu Hv].
    rewrite <- V, lowPart_Tv.
    assert (A : lowW (Tv v) (length v) = v) by exact (lowW_eq _ [] _ Hv eq_refl).
    rewrite A. intro F. apply andb_prop in F as [B F].
    apply okW_crit2; [exact Hu|apply okb_ok, F|apply N.leb_le, B].
  - assert (B : lowPart j (Tv W) = Tv W).
    { rewrite lowPart_mod. apply N.mod_small.
      apply (N.lt_le_trans _ (4 ^ N.of_nat (S (length W)))); [|apply N.pow_le_mono_r; lia].
      pose proof (Tv_bnd W). lia. }
    rewrite B. intro F. apply andb_prop in F as [_ F].
    replace j with ((j - length W) + length W)%nat in F by lia.
    rewrite lowW_zeros in F by (intros; apply Tv_digit_high; lia).
    assert (A : lowW (Tv W) (length W) = W) by exact (lowW_eq _ [] _ Hn eq_refl).
    rewrite A in F. apply okb_ok in F.
    induction (j - length W)%nat as [|n IH]; [exact F|apply IH; exact (proj1 F)].
Qed.
Local Close Scope N_scope.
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
Lemma ana_inv_core P rho : (rho < LpN P)%N ->
  (Nat.ltb 0 P && nfb (removelast (blkN P rho)) && isDDp (last (blkN P rho) pA))%bool = true ->
  InvB P rho (sD (blkN P rho)) (last (blkN P rho) pA).
Proof.
  intros Hr E. apply andb_prop in E as [E Hb]. apply andb_prop in E as [HP Hn]. apply Nat.ltb_lt in HP.
  set (W := blkN P rho) in *.
  assert (HW : W <> []) by (intro E0; pose proof (blkN_length P rho) as HL; fold W in HL; rewrite E0 in HL; cbn in HL; lia).
  pose proof (app_removelast_last pA HW) as EW.
  assert (Hf : fzl W = true) by (rewrite EW; apply fzl_nfb; exact Hn).
  destruct (blk_okW P rho Hr Hf) as [Hok Hv]. fold W in Hok, Hv.
  exists (removelast W). rewrite <- EW. repeat split; try assumption.
  - exact (nfb_NF _ Hn).
  - pose proof (blkN_length P rho) as HL. fold W in HL. rewrite EW, length_app in HL. cbn in HL. lia.
  - destruct (last W pA); cbn in Hb; try discriminate; auto.
Qed.
Lemma anaS_ok P s : FInv P s (anaS P s).
Proof.
  unfold anaS. rewrite lin3e0_fastphi.LpF_eq.
  destruct (N.eqb_spec s 0) as [|Hs0]; [exact I|].
  set (xm := (s <=? LpN P)%N).
  set (rho := if xm then (s - 1)%N else (s - LpN P - 1)%N).
  destruct (N.ltb_spec rho (LpN P)) as [Hr|]; [|exact I].
  rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_eq.
  destruct (Nat.ltb 0 P && nfb (removelast (blkN P rho)) && isDDp (last (blkN P rho) pA))%bool eqn:E; [|exact I].
  split; [reflexivity|]. split.
  - unfold sOf, rho, xm. destruct (N.leb_spec s (LpN P)); lia.
  - exact (ana_inv_core P rho Hr E).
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

Module lin3s5_vdesc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3s3_vdesc.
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
Lemma usedEnd0 q T : usedEndF q T = 0%nat.
Proof.
  unfold usedEndF, cdiff, phiOF, lin3e1b_fastphi2.phiONW2.
  rewrite <- lin3e0_fastphi.blkW_fast, <- lin3e1b_fastphi2.blkW2_eq.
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
Lemma shiftl_LpN q : N.shiftl 1 (N.of_nat (2 * q + 3)) = 6 * LpN q + 2.
Proof.
  rewrite N.shiftl_1_l. induction q as [|q IH]; [reflexivity|].
  rewrite LpN_S. replace (N.of_nat (2 * S q + 3)) with (N.of_nat (2 * q + 3) + 2) by lia.
  rewrite N.pow_add_r. lia.
Qed.
Lemma tail_or T : (tail_eqb T tE || tail_eqb T t1)%bool = true -> T = tE \/ T = t1.
Proof. intro E. apply orb_prop in E as [E|E]; apply tail_eqb_eq in E; [left|right]; exact E. Qed.
End lin3s9_fresh.

Module lin3s8_bor.
Import Individual62 ES_v3 lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker lin3d31_child lin3m3_child lin3s5_child lin3s7_blk lin3s7_cells
 lin3s7_child List Arith Lia ZArith NArith Bool ListNotations.
Local Open Scope N_scope.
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
(* Twelve digits suffice for the accelerated jumps used here. A failed
   window check leaves the evaluator free to take the next alternative. *)
Definition windowSize : nat := 12.
Definition critb8 := fits windowSize.
(* G = 6 * LpN p consists of p+1 pairs of ones followed by one
   zero. Count the pairs directly, rejecting at the first wrong bit. *)
Fixpoint pairs11 (x : positive) (a : nat) : option nat :=
  match x with
  | xI xH => Some a
  | xI (xI y) => pairs11 y (S a)
  | _ => None
  end.
Lemma pairs11_iff : forall x a p, pairs11 x a = Some p <->
  exists j, p = (a+j)%nat /\ N.pos x = 3 * LpN j.
Proof.
  fix IH 1. intros [[x|x|]|x|] a p; cbn [pairs11].
  - rewrite IH. split.
    + intros [j [-> H]]. exists (S j). rewrite lin3s7_blk.LpN_S. lia.
    + intros [[|j] [E H]]; [cbn [LpN] in H; lia|].
      exists j. rewrite lin3s7_blk.LpN_S in H. lia.
  - split; [discriminate|]. intros [[|j] [_ H]]; cbn [LpN] in H; lia.
  - split.
    + intro H. injection H as <-. exists O. split; [lia|reflexivity].
    + intros [[|j] [E H]]; [f_equal;lia|]. pose proof (lin3s7_blk.LpN_pos j). cbn [LpN] in H. lia.
  - split; [discriminate|]. intros [[|j] [_ H]]; cbn [LpN] in H; lia.
  - split; [discriminate|]. intros [j [_ H]]. pose proof (lin3s7_blk.LpN_pos j). lia.
Qed.
Definition readGap G :=
  match G with Npos (xO x) => pairs11 x 0 | _ => None end.
Lemma readGap_iff G p : readGap G = Some p <-> G = 6 * LpN p.
Proof.
  pose proof (lin3s7_blk.LpN_pos p).
  destruct G as [|[x|x|]]; cbn [readGap]; try (split; [discriminate|lia]).
  rewrite pairs11_iff. split.
  - intros [j [-> E]]. cbn [Nat.add]. lia.
  - intro E. exists p. split; [reflexivity|lia].
Qed.
Definition regularGap G :=
  match readGap G with
  | Some (S j) => Some (lin3e0_fastphi.LpF (S j), 2 * lin3z09_word.ofn (S (S j)) + 1)
  | _ => None
  end.
Lemma gap_ok G Lg e : regularGap G = Some (Lg,e) ->
  exists j, Lg = LpN (S j) /\ G = 6 * Lg /\ 2 ^ e = G + 2.
Proof.
  unfold regularGap. destruct (readGap G) as [[|j]|] eqn:E; try discriminate.
  intro H. injection H as <- <-. apply readGap_iff in E. subst G. exists j.
  rewrite lin3e0_fastphi.LpF_eq, lin3z09_word.ofn_eq, lin3s11_tape.gap_pow.
  replace (N.of_nat (2*S j+3)) with (2*N.of_nat (S (S j))+1) by lia. auto.
Qed.
Lemma gap_complete p : (1 <= p)%nat ->
  regularGap (6 * LpN p) = Some (LpN p, 2 * N.of_nat (S p) + 1).
Proof.
  destruct p as [|p]; [lia|]. intros _. unfold regularGap.
  rewrite (proj2 (readGap_iff _ (S p)) eq_refl), lin3e0_fastphi.LpF_eq, lin3z09_word.ofn_eq. reflexivity.
Qed.

(* Read the binary number above the gap.  A whole zero digit has two
   bits, so skipping any number of such digits leaves this parity intact. *)
Fixpoint oddZeros (p : positive) : bool :=
  match p with xO q => negb (oddZeros q) | _ => false end.
Definition borrowBit p : N := if oddZeros p then 1 else 0.
Lemma borrowBit_le p : borrowBit p <= 1.
Proof. unfold borrowBit. destruct (oddZeros p); lia. Qed.

Lemma first_digit : forall p T n, T / 4 ^ N.of_nat n = N.pos p ->
  exists c, let z := (T / 4 ^ N.of_nat (c+n)) mod 4 in
    z <> 0 /\ odd1 (pairOf z) = borrowBit (xO p) /\
    forall k, (k < c)%nat -> (T / 4 ^ N.of_nat (k+n)) mod 4 = 0.
Proof.
  fix IH 1. intros p T n H.
  assert (K : forall a, a mod 4 = N.land a 3).
  { intro a. change 3 with (N.ones 2). rewrite N.land_ones. reflexivity. }
  destruct p as [[p|p|]|[p|p|]|];
    try (exists O; cbn [Nat.add]; rewrite H, K; split; [discriminate|split; [reflexivity|intros; lia]]).
  assert (E : T / 4 ^ N.of_nat (S n) = N.pos p).
  { rewrite pow4_S, N.mul_comm, <- N.Div0.div_div, H.
    change (4 * N.pos p / 4 = N.pos p). rewrite N.mul_comm. apply N.div_mul. discriminate. }
  destruct (IH p T (S n) E) as (c & H1 & H2 & H3).
  exists (S c). replace (S c+n)%nat with (c+S n)%nat by lia.
  split; [exact H1|]. split.
  - unfold borrowBit in *. cbn [oddZeros] in *. rewrite Bool.negb_involutive. exact H2.
  - intros [|k] Hk.
    + cbn [Nat.add]. rewrite H, K. reflexivity.
    + replace (S k+n)%nat with (k+S n)%nat by lia. apply H3; lia.
Qed.

Lemma loan w b j p : NF w -> (b = pDp \/ b = pD) ->
  Tv (w ++ [b]) / (2 * 4 ^ N.of_nat (S (S j))) = N.pos p ->
  exists W', moved j b (w ++ [b]) W' (borrowBit p).
Proof.
  intros Hw Hb H. rewrite N.mul_comm, <- N.Div0.div_div in H.
  set (t := Tv (w ++ [b]) / 4 ^ N.of_nat (S (S j))) in *.
  destruct p as [p|p|].
  - change (t / 2 = 2 * N.pos p + 1) in H.
    apply jump_dec; [exact Hw|exact Hb|]. fold t. clearbody t. lia.
  - change (t / 2 = 2 * N.pos p) in H.
    assert (E : Tv (w ++ [b]) / 4 ^ N.of_nat (S (S (S j))) = N.pos p).
    { rewrite pow4_S, N.mul_comm, <- N.Div0.div_div. fold t. clearbody t. lia. }
    assert (Ht : t mod 4 <= 1) by (clearbody t; lia).
    destruct (first_digit p _ _ E) as (c & Hz & He & Hzero).
    rewrite <- He. apply jump_bor; [exact Hw|exact Hb|exact Ht|exact Hz|exact Hzero].
  - apply jump_dec; [exact Hw|exact Hb|]. fold t. clearbody t. lia.
Qed.

Definition fastStep8 (P : nat) (rho D : N) (b : ps) (G : N) : option (N * N * N) :=
  match regularGap G with
  | Some (Lg,e) =>
    match N.shiftr (3 * rho - D) e with
    | N.pos p =>
      let d := borrowBit p in
      let k := 2 * Lg - d in
      let D' := Dnext b D + 3 * d in
      let r := rho - k in
      if critb8 (3 * r - D') D' then Some (k, 4 * r - D', D') else None
    | _ => None
    end
  | None => None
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
Lemma loan_words P rho D b G Lg e p : InvB P rho D b ->
  regularGap G = Some (Lg,e) -> N.shiftr (3 * rho - D) e = N.pos p ->
  let k := 2 * Lg - borrowBit p in
  let D' := Dnext b D + 3 * borrowBit p in
  exists W W', okW W /\ length W = P /\ valW W = rho /\
    NF W' /\ length W' = P /\ valW W' + k = rho /\ sD W' = D' /\
    3 * k + cellsW W' + 2 = G + cellsW W /\ 6 <= G /\ 1 <= k /\
    Tv W' + (G + 2) = 3 * rho - D + bD b /\ D + 2 <= D' + bD b.
Proof.
  intros HI Eg Et k D'. destruct (gap_ok _ _ _ Eg) as (j & EL & EG & EE).
  destruct (jump_out P rho D b j Lg (borrowBit p) HI EL) as
    (W & W' & Hok & Hl & Hv & Hn & Hl' & Hv' & HD' & HC).
  { intros w Hn Hb HT EQ. apply loan; [exact Hn|exact Hb|].
    rewrite N.shiftr_div_pow2, EE in Et. rewrite HT, <- EQ, EG in *.
    replace (2 * (3 * Lg + 1)) with (6 * Lg + 2) by lia. exact Et. }
  pose proof (borrowBit_le p) as Hp. pose proof (LpN_pos (S j)) as HL.
  pose proof (T_rel W') as HT'. rewrite HD' in HT'.
  destruct HI as (w & _ & _ & _ & Hv0 & HD & Hb).
  pose proof (T_rel (w ++ [b])) as HT. rewrite Hv0, HD in HT.
  assert (ED : Dnext b D + bD b = D + 2).
  { rewrite <- HD, sD_app. destruct Hb as [->| ->]; cbn [Dnext bD sD dlt]; lia. }
  exists W,W'. repeat split; try assumption; lia.
Qed.

Theorem fastStep8_core P rho D b G k rho2 D2 :
  InvB P rho D b -> fastStep8 P rho D b G = Some (k,rho2,D2) ->
  StepCore P rho G k rho2 D2.
Proof.
  intros HI. unfold fastStep8.
  destruct (regularGap G) as [[Lg e]|] eqn:Eg; [|discriminate].
  destruct (N.shiftr _ _) as [|p] eqn:Et; [discriminate|]. cbv zeta.
  destruct (critb8 _ _) eqn:Hc; [|discriminate]. injection 1 as <- <- <-.
  destruct (loan_words _ _ _ _ _ _ _ _ HI Eg Et) as
    (W & W' & Hok & Hl & Hv & Hn & Hl' & Hv' & HD' & HC & HG & Hk & _).
  assert (HvW : valW W' = rho - (2 * Lg - borrowBit p)) by lia.
  assert (Hok' : okW W').
  { apply (fits_ok windowSize W' Hn). pose proof (T_rel W') as T.
    replace (Tv W') with (3 * valW W' - sD W') by lia. rewrite HvW, HD'. exact Hc. }
  destruct (snoc_part _ _ Hok' Hn HD') as [S1 S2].
  exists W,W'. repeat split; try assumption. rewrite S2, HvW. reflexivity.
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
Lemma fastOf8_ok P s f G k1 LP2 xm rho2 D2 b2 H : FInv P s f -> fastOf8 P f G = Some (k1, (LP2, xm, rho2, D2, b2)) ->
  stepb P s G H (k1, 2%nat, 0%nat, S P, sOf xm LP2 rho2) = Some H /\ FInv (S P) (sOf xm LP2 rho2) (Some (LP2, xm, rho2, D2, b2)).
Proof.
  destruct f as [[[[[LP xm0] rho] D] b]|]; [|discriminate]. intros (-> & -> & HI). cbn [fastOf8].
  destruct (fastStep8 P rho D b G) as [[[k rho2'] D2']|] eqn:Ef; [|discriminate].
  intro E. injection E as <- <- <- <- <- <-.
  destruct (fastStep8_ok P xm0 rho D b G H k rho2' D2' HI Ef) as [Hs HI2].
  split; [exact Hs|]. split; [reflexivity|]. split; [reflexivity|exact HI2].
Qed.
Local Close Scope N_scope.
End lin3s8_bor.
