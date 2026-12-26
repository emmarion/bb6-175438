From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3s5_child lin3s6_kd lin3s9_child lin3s9_uo.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_core lin3s10_lm lin3s7_cells lin3s7_child lin3s8_bor lin3m3_child lin3s11_tape lin3r13_tlaw lin3r14_win lin3r14_train lin3r14_mf lin3s11_train lin3s15_child.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma gC_LpN j : gC j = 6 * LpN j.
Proof.
  unfold gC. rewrite N.shiftl_1_l. pose proof (gap_pow j) as H. lia.
Qed.
Section Climb.
Variables fu fc : nat.
Theorem chainG_train m : forall j P s xm rho D b acc kk rho' D', (S m <= j)%nat ->
  fsRun P rho D b (regGaps (S j) (S m)) = Some (kk, rho', D') ->
  chainG fu fc j P s (gC (S j)) (Some ((LpN P, xm, rho, D, b) : fstate)) acc =
  chainG fu fc (j - S m) (P + S m) (sOf xm (LpN (P + S m)) rho') (gC (S j - S m))
    (Some ((LpN (P + S m), xm, rho', D', pDp) : fstate)) (acc + 3 * kk).
Proof.
  induction m as [|m IH]; intros j P s xm rho D b acc kk rho' D' Hj Hr;
    (destruct j as [|j']; [lia|]);
    change (regGaps (S (S j')) (S ?m1)) with (6 * LpN (S (S j')) :: regGaps (S j') m1) in Hr;
    cbn [fsRun] in Hr; rewrite <- gC_LpN in Hr;
    destruct (fastStep8 P rho D b (gC (S (S j')))) as [[[k1 rho2] D2]|] eqn:Ef; try discriminate;
    cbn [chainG]; unfold fastOf8; rewrite Ef.
  - cbn [regGaps fsRun] in Hr. injection Hr as <- <- <-.
    replace (S j' - 1)%nat with j' by lia. replace (S (S j') - 1)%nat with (S j') by lia.
    replace (P + 1)%nat with (S P) by lia. cbn [LpN]. f_equal. lia.
  - destruct (fsRun (S P) rho2 D2 pDp (regGaps (S j') (S m))) as [[[k2 rho3] D3]|] eqn:Er; [|discriminate].
    injection Hr as <- <- <-.
    replace (4 * LpN P + 1) with (LpN (S P)) by reflexivity.
    rewrite (IH j' (S P) _ xm rho2 D2 pDp _ k2 rho3 D3 ltac:(lia) Er).
    replace (j' - S m)%nat with (S j' - S (S m))%nat by lia.
    replace (S P + S m)%nat with (P + S (S m))%nat by lia.
    replace (S j' - S m)%nat with (S (S j') - S (S m))%nat by lia.
    f_equal. lia.
Qed.
Definition trainJ (j P : nat) (G : N) (f : option fstate) : option (nat * N * N * fstate * N) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    if (Nat.leb 1 j && (G =? gC (S j)) && (LP =? lin3e0_fastphi.LpF P) && trainChkN P (3 * rho - Dv) Dv b (S j) j)%bool
    then
      let '(rho', Dv') := regStateF P rho Dv b (S j) j in
      let LP' := lin3e0_fastphi.LpF (P + j) in
      Some ((P + j)%nat, sOf xm LP' rho', gC (S j - j), (LP', xm, rho', Dv', pDp), gS2C (S j) j + Dv - Dv' - bD b)
    else None
  | None => None
  end.
Definition sizeOK (j : nat) (f : option fstate) : bool :=
  match f with Some (_, _, rho, Dv, _) => (2 * 4 ^ N.of_nat (S (S j)) <=? 3 * rho - Dv) | None => false end.
Fixpoint chainGT (tries j : nat) (P : nat) (s G : N) (f : option fstate) (acc : N) {struct j}
  : option ((nat * N * nat) * N) :=
  match j with
  | O => lin3s9_child.chainF8A fu fc P s G f [6] acc
  | S j' =>
    let try := (Nat.ltb 0 tries && sizeOK j f)%bool in
    match (if try then trainJ j P G f else None) with
    | Some (P', s', G', f', inc) => chainG fu fc 0 P' s' G' (Some f') (acc + inc)
    | None =>
      let t' := if try then Nat.pred tries else tries in
      let H := gC (S j') in
      match fastOf8 P f G with
      | Some (k1, (LP2, xm, rho2, D2, b2)) =>
        chainGT t' j' (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) (acc + 3 * k1)
      | None =>
        match slowStep fu fc P s G H with
        | Some (st, G') =>
          let '(_, _, _, P2, s2) := st in chainGT t' j' P2 s2 G' (anaS P2 s2) (acc + stepIncN st)
        | None => None
        end
      end
    end
  end.
Lemma trainJ_eq j P s G f acc r : FInv P s f -> trainJ j P G f = Some r ->
  let '(P', s', G', f', inc) := r in chainG fu fc 0 P' s' G' (Some f') (acc + inc) = chainG fu fc j P s G f acc.
Proof.
  destruct f as [[[[[LP xm] rho] Dv] b]|]; [|discriminate]. intros (HLP & Hs & HI). unfold trainJ.
  destruct (Nat.leb 1 j && (G =? gC (S j)) && (LP =? lin3e0_fastphi.LpF P) && trainChkN P (3 * rho - Dv) Dv b (S j) j)%bool
    eqn:Ec; [|discriminate].
  apply andb_prop in Ec as [Ec Ek]. apply andb_prop in Ec as [Ec _]. apply andb_prop in Ec as [Hj HG].
  apply Nat.leb_le in Hj. apply N.eqb_eq in HG. subst G LP.
  rewrite trainChkN_eq in Ek.
  destruct (trainChk_sound _ _ _ _ _ _ HI Ek) as (Hm & kk & rho' & Dv' & Hr).
  destruct (regState_ok P rho Dv b (S j) j kk rho' Dv' HI ltac:(lia) ltac:(lia) Hr) as [ES Ek3].
  rewrite regStateF_eq, ES. intro H. injection H as <-. cbv beta iota.
  destruct j as [|j0]; [lia|].
  pose proof (chainG_train j0 (S j0) P s xm rho Dv b acc kk rho' Dv' ltac:(lia) Hr) as E.
  rewrite E.
  rewrite lin3e0_fastphi.LpF_eq. replace (S j0 - S j0)%nat with 0%nat by lia.
  f_equal. lia.
Qed.
Theorem chainGT_eq j : forall tries P s G f acc, FInv P s f ->
  chainGT tries j P s G f acc = chainG fu fc j P s G f acc.
Proof.
  induction j as [|j' IH]; intros tries P s G f acc HF; [reflexivity|].
  cbn [chainGT]. cbv zeta.
  destruct (if (Nat.ltb 0 tries && sizeOK (S j') f)%bool then trainJ (S j') P G f else None)
    as [[[[[P' s'] G'] f'] inc]|] eqn:EJ.
  - destruct (Nat.ltb 0 tries && sizeOK (S j') f)%bool; [|discriminate].
    exact (trainJ_eq (S j') P s G f acc _ HF EJ).
  - cbn [chainG].
    destruct f as [[[[[LP xm] rho] Dv] b]|] eqn:Ef0.
    + unfold fastOf8. destruct (fastStep8 P rho Dv b G) as [[[k1 rho2] D2]|] eqn:Ef.
      * apply IH. destruct HF as (HLP & Hs & HI). subst LP.
        destruct (fastStep8_ok P xm rho Dv b G 0 k1 rho2 D2 HI Ef) as [_ HI2].
        split; [reflexivity|]. split; [reflexivity|exact HI2].
      * destruct (slowStep fu fc P s G (gC (S j'))) as [[st G2]|]; [|reflexivity].
        destruct st as [[[[a1 a2] a3] P2] s2]. apply IH, anaS_ok.
    + cbn [fastOf8]. destruct (slowStep fu fc P s G (gC (S j'))) as [[st G2]|]; [|reflexivity].
      destruct st as [[[[a1 a2] a3] P2] s2]. apply IH, anaS_ok.
Qed.
End Climb.
Definition childRunT (tries fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match lin3s5_child.genHead fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match lin3s5_child.childChkHead P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainGT fu fc tries (P - 1) P0 s0 G0 (anaS P0 s0) 0 with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Theorem childRunT_eq tries fs fu fc P rho gbc : childRunT tries fs fu fc P rho gbc = childRun16 fs fu fc P rho gbc.
Proof.
  unfold childRunT, childRun16.
  destruct (lin3s5_child.genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|reflexivity].
  destruct (lin3s5_child.childChkHead P rho gbc (k1, gc, kr, P0, s0)) as [[G0 c]|]; [|reflexivity].
  rewrite chainGT_eq by apply anaS_ok. reflexivity.
Qed.
Local Close Scope N_scope.
Definition try_childTF_v (tries fs fu fc : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        (3 <=? Pb)%nat)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (rle_cells (WOvC Pb)) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match childRunT tries fs fu fc (Pb - 1) rho gbc with
        | Some (P', s', uf, inc, cE) =>
          let U := (lin3s9_uo.UoQ (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
          if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
            Some (lm_out (vL0 v) (inc + vn v) (enc (phiONC P' s')) t1
                    (pushn S0 (Z.to_N (Z.of_N Gr - Z.of_nat cE - U)) Rt), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end.
Theorem try_childTF_v_eq tries fs fu fc v c : try_childTF_v tries fs fu fc v c = try_child16F_v fs fu fc v c.
Proof.
  unfold try_childTF_v, try_child16F_v.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] gbc] R1]; try reflexivity.
  destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  rewrite childRunT_eq. reflexivity.
Qed.
From L3 Require Import lin3s14_lmove lin3s14_rmac2 lin3s15_lift.
Definition childLRT (tries : nat) : lsmac :=
  liftLR (try_childTF_v tries lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG.
Theorem childLRT_sound tries : LSound (childLRT tries).
Proof.
  apply (liftLR_sound _ _ lin3s9_child.try_child10).
  - exact lin3s9_child.try_child10_sound.
  - intros c v H. rewrite try_childTF_v_eq, try_child16F_v_eq. exact (try_child10F_v_eq _ _ _ c v H).
  - intros v c c2 c' k X Hg H. rewrite try_childTF_v_eq, try_child16F_v_eq in *. exact (child10_local v c c2 c' k X Hg H).
  - intros v c c2 X. rewrite !try_childTF_v_eq. apply child16_appL.
Qed.
