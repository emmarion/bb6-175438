From Coq Require Import Lia. Unset Lia Cache. Unset Nia Cache.
(* lin3z09: text and proofs of lin3z04_child.v over the word map lin3z09_blk.blkY (constant work per letter); same theorems.
   For L3 = 1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_rules lin3t_round lin3t_lang lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3e1b_sim9 lin3s2_train lin3m3_child lin3s5_child.
From L3 Require Import lin3c2_coll lin3d31_child.
From L3 Require Import lin3s7_blk lin3s7_cells lin3s7_child lin3s8_bor.
From L3 Require lin3e1b_fastphi2 lin3e0_fastphi lin3s4_traing lin3s5_vdesc lin3d25_window lin3d39_inst lin3m2_rcfg lin3m3_ovf lin3c1_cfast lin3c1_cfast2 lin3s6_kd lin3c4_cdiv lin3s_frame lin3c9_glue lin3d23_casc lin3c2_coll.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3s4_sim lin3s10_phi lin3s10_core lin3s10_lm lin3s7_cells lin3s7_child lin3s8_bor lin3m3_child lin3s11_tape lin3r13_tlaw lin3r14_win lin3r14_train lin3r14_mf lin3s11_train lin3s15_child lin3s11_frame lin3s14_ltape lin3s14_lmove lin3s14_rmac2 lin3s15_lift lin3s16_ctrain.
From L3 Require lin3c3_marker lin3s9_child lin3s9_fresh lin3s9_uo lin3s6_kd lin3s5_child lin3e0_fastphi lin3c4_cchild lin3c4_cdiv lin3e47_chain.
From L3 Require Import lin3c7_child lin3z09_blk.
From L3 Require Import lin3z09_h2 lin3z09_kern lin3z09_win lin3z09_fin.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3z09_reg.


(* ---------- the head of CHILD over the linear word map ---------- *)
Definition phiENX (P : nat) (rho : N) : list nat := (2 :: dg (blkY P rho) ++ [0])%nat.
Lemma phiENX_eq P rho : phiENX P rho = lin3e1b_fastphi2.phiENW2 P rho.
Proof. unfold phiENX, lin3e1b_fastphi2.phiENW2. rewrite blkY_W2. reflexivity. Qed.
Lemma phiONH2_eq P s : phiONH2 P s = lin3e1b_fastphi2.phiONW2 P s.
Proof. unfold phiONH2, lin3e1b_fastphi2.phiONW2. rewrite !blkY_W2. exact eq_refl. Qed.
Definition VplX (Pb : nat) : list rt := enc (dg (blkY Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]).
Lemma VplX_eq Pb : VplX Pb = lin3c4_cchild.VplN2 Pb.
Proof. unfold VplX, lin3c4_cchild.VplN2. rewrite blkY_W2. reflexivity. Qed.
Lemma usedX_eq F s k : usedWQH F s k = usedW F s k.
Proof. rewrite usedWQH_eq. apply lin3s5_vdesc.usedWQ_eq. Qed.
Lemma anaSH2_eq P s : anaSH2 P s = anaS P s.
Proof. unfold anaSH2, lin3s7_child.anaS. cbv zeta. rewrite !blkY_W2. exact eq_refl. Qed.
Definition jumpKX : fam -> N -> N -> N := jumpKY.
Lemma jumpKX_eq F s G : jumpKX F s G = jumpKW F s G.
Proof. exact (jumpKY_eq F s G). Qed.
(* ---------- canonical search, the two literal steps and the chain ---------- *)
Definition isCanonY (X : list rt) (T : tailT) : option (nat * N * list nat) :=
  match rt2dgA X 0 [] with
  | Some Dl =>
    match decodeY Dl T with
    | Some (FO P0 Tq, s0) =>
      if tail_eqb Tq T then if (s0 <=? 2 * lin3e0_fastphi.LpF P0)%N then
        let D := phiONH2 P0 s0 in if rts_eqb X (enc D) then Some (P0, s0, D) else None
      else None else None
    | _ => None
    end
  | None => None
  end.
Lemma isCanonY_eq X T : isCanonY X T = isCanonO2 X T.
Proof.
  unfold isCanonY, isCanonO2. destruct (rt2dgA X 0 []) as [Dl|]; [|reflexivity]. rewrite decodeY_eq. destruct (decodeW Dl T) as [[[P0 Tq|P0 Tq|P0|P0] s0]|]; try reflexivity.
  rewrite lin3e0_fastphi.LpF_eq, phiOY_eq. destruct (tail_eqb Tq T); reflexivity.
Qed.
Fixpoint canonStrideY (w fuel : nat) (X : list rt) (T : tailT) (k : nat) : option (nat * nat * N) :=
  match isCanonY X T with
  | Some (P0, s0, _) => Some (k, P0, s0)
  | None => match fuel with
            | O => None
            | S f => match iterC w X T with Some (Y, T', _) => canonStrideY w f Y T' (k + w) | None => None end
            end
  end.
Lemma canonStrideY_eq w fuel : forall X T k, canonStrideY w fuel X T k = canonStride w fuel X T k.
Proof.
  induction fuel as [|f IH]; intros X T k; cbn [canonStrideY canonStride]; rewrite isCanonY_eq; [reflexivity|].
  destruct (isCanonO2 X T) as [[[a b] D]|]; [reflexivity|]. destruct (iterC w X T) as [[[Y T'] u]|]; [apply IH|reflexivity].
Qed.
Definition canonHintY (w fc : nat) (X : list rt) (T : tailT) : option (nat * nat * N * list nat) :=
  match isCanonY X T with
  | Some (P2, s2, Dd) => Some (0%nat, P2, s2, Dd)
  | None => match canonStrideY w fc X T 0 with Some (k, P2, s2) => Some (k, P2, s2, phiONH2 P2 s2) | None => None end
  end.
Lemma canonHintY_eq w fc X T : canonHintY w fc X T = canonHint w fc X T.
Proof.
  unfold canonHintY, canonHint. rewrite isCanonY_eq, canonStrideY_eq. destruct (isCanonO2 X T) as [[[a b] D]|]; [reflexivity|].
  destruct (canonStride w fc X T 0) as [[[a b] c]|]; [rewrite phiOY_eq|]; reflexivity.
Qed.
Definition slowStepY (fu fc : nat) (P : nat) (s G H : N) :=
  let c0 := cellsO P s in
  match jumpHint2Y fu P s G c0 (-2)%Z with
  | None => None
  | Some (k1, Dk) =>
    let u := (3 * k1 + N.of_nat (cellsD Dk) - c0)%N in
    let gcN := (G - u)%N in let gc := N.to_nat gcN in
    if ((k1 <=? s) && (s <=? 2 * LpN P) && (u + gcN =? G))%N then
      let X := enc Dk ++ lin3c3_marker.dgt gc ++ [T0] in
      match canonHintY 16 fc X tE with
      | Some (k2, P2, s2, D2) =>
        match iterC k2 X tE with
        | Some (Y, tE, u) =>
          if rts_eqb Y (enc D2) then if (N.of_nat u <=? H)%N then if (s2 <=? 2 * LpN P2)%N
          then Some ((k1, gc, k2, P2, s2), (H - N.of_nat u)%N) else None else None else None
        | _ => None
        end
      | None => None
      end
    else None
  end.
Lemma slowStepY_eq fu fc P s G H : slowStepY fu fc P s G H = slowStep fu fc P s G H.
Proof.
  unfold slowStepY, slowStep. cbv zeta. rewrite cellsO_eq, phiOY_eq, jumpHint2Y_eq.
  destruct (jumpHint2 fu P s G _ (-2)%Z) as [[k1 Dk]|]; [|reflexivity]. unfold stepOK, usedD. rewrite N2Nat.id.
  destruct (_ && _ && _)%bool; [|reflexivity]. rewrite canonHintY_eq. destruct (canonHint 16 fc _ tE) as [[[[k2 P2] s2] D2]|]; [|reflexivity].
  destruct (iterC k2 _ tE) as [[[Y TT] u]|]; [|reflexivity]. destruct TT; try reflexivity. destruct (rts_eqb _ _); [|reflexivity]. destruct (_ <=? H)%N; reflexivity.
Qed.
Definition finalStepY (fu fc : nat) (P : nat) (s G : N) :=
  let c0 := cellsO P s in
  match jumpHint2Y fu P s G c0 (-2)%Z with
  | None => None
  | Some (k1, Dk) =>
    let u := (3 * k1 + N.of_nat (cellsD Dk) - c0)%N in
    let gcN := (G - u)%N in let gc := N.to_nat gcN in
    if ((k1 <=? s) && (s <=? 2 * LpN P) && (u + gcN =? G))%N then
      let X := enc Dk ++ lin3c3_marker.dgt gc ++ [T0; T1; T0] in
      match canonHintY 1 fc X t1 with
      | Some (kf, Pf, sf, Df) =>
        match iterC kf X t1 with
        | Some (Y, t1, u) => if rts_eqb Y (enc Df) then Some ((k1, gc, kf, Pf, sf), (Pf, sf, u)) else None
        | _ => None
        end
      | None => None
      end
    else None
  end.
Lemma finalStepY_eq fu fc P s G : finalStepY fu fc P s G = finalStep fu fc P s G.
Proof.
  unfold finalStepY, finalStep. cbv zeta. rewrite cellsO_eq, phiOY_eq, jumpHint2Y_eq.
  destruct (jumpHint2 fu P s G _ (-2)%Z) as [[k1 Dk]|]; [|reflexivity]. unfold stepOK, usedD. rewrite N2Nat.id.
  destruct (_ && _ && _)%bool; [|reflexivity]. rewrite canonHintY_eq. reflexivity.
Qed.
Fixpoint chainFY (fu fc : nat) (P : nat) (s G : N) (f : option fstate) (Hs : list N) (acc : N) {struct Hs} : option ((nat * N * nat) * N) :=
  match Hs with
  | H :: Hs' =>
    match lin3c4_cchild.fastOf8D P f G with
    | Some (k1, (LP2, xm, rho2, D2, b2)) => chainFY fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs' (acc + 3 * k1)%N
    | None =>
      match slowStepY fu fc P s G H with
      | Some (st, G') => let '(_, _, _, P2, s2) := st in chainFY fu fc P2 s2 G' (anaSH2 P2 s2) Hs' (acc + stepIncN st)%N
      | None => None
      end
    end
  | [] => match finalStepY fu fc P s G with Some (fin, r) => Some (r, (acc + stepIncN fin)%N) | None => None end
  end.
Lemma chainFY_eq fu fc Hs : forall P s G f acc, chainFY fu fc P s G f Hs acc = lin3s9_child.chainF8A fu fc P s G f Hs acc.
Proof.
  induction Hs as [|H Hs IH]; intros P s G f acc; cbn [chainFY lin3s9_child.chainF8A].
  - rewrite finalStepY_eq. reflexivity.
  - rewrite lin3c4_cchild.fastOf8D_eq, slowStepY_eq. destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|]; [apply IH|].
    destruct (slowStep fu fc P s G H) as [[[[[[k1 gc] k2] P2] s2] G']|]; [|reflexivity]. rewrite anaSH2_eq. apply IH.
Qed.
Local Open Scope N_scope.
Definition trainJY (j P : nat) (G : N) (f : option fstate) : option (nat * N * N * fstate * N) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    if Nat.leb 1 j then if G =? gC (S j) then if LP =? lin3e0_fastphi.LpF P then if trainChkY P (3 * rho - Dv) Dv b (S j) j then
      let '(rho', Dv') := regStateF P rho Dv b (S j) j in
      let LP' := lin3e0_fastphi.LpF (P + j) in
      Some ((P + j)%nat, sOf xm LP' rho', gC (S j - j), (LP', xm, rho', Dv', pDp), gS2C (S j) j + Dv - Dv' - bD b)
    else None else None else None else None
  | None => None
  end.
Lemma trainJY_eq j P G f : trainJY j P G f = trainJ j P G f.
Proof.
  unfold trainJY, trainJ. destruct f as [[[[[LP xm] rho] Dv] b]|]; [|reflexivity]. rewrite trainChkY_eq.
  destruct (Nat.leb 1 j); [|reflexivity]. destruct (G =? _); [|reflexivity]. destruct (LP =? _); reflexivity.
Qed.
Fixpoint chainGY (fu fc tries j : nat) (P : nat) (s G : N) (f : option fstate) (acc : N) {struct j} : option ((nat * N * nat) * N) :=
  match j with
  | O => chainFY fu fc P s G f [6] acc
  | S j' =>
    let try := (Nat.ltb 0 tries && sizeOK j f)%bool in
    match (if try then trainJY j P G f else None) with
    | Some (P', s', G', f', inc) => chainFY fu fc P' s' G' (Some f') [6] (acc + inc)
    | None =>
      let t' := if try then Nat.pred tries else tries in
      let H := gC (S j') in
      match lin3c4_cchild.fastOf8D P f G with
      | Some (k1, (LP2, xm, rho2, D2, b2)) => chainGY fu fc t' j' (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) (acc + 3 * k1)
      | None =>
        match slowStepY fu fc P s G H with
        | Some (st, G') => let '(_, _, _, P2, s2) := st in chainGY fu fc t' j' P2 s2 G' (anaSH2 P2 s2) (acc + stepIncN st)
        | None => None
        end
      end
    end
  end.
Lemma chainGY_eq fu fc j : forall tries P s G f acc, chainGY fu fc tries j P s G f acc = chainGTD fu fc tries j P s G f acc.
Proof.
  induction j as [|j' IH]; intros tries P s G f acc; [apply chainFY_eq|].
  cbn [chainGY chainGTD]. cbv zeta. rewrite trainJY_eq, trainJD_eq.
  destruct (if (Nat.ltb 0 tries && sizeOK (S j') f)%bool then trainJ (S j') P G f else None) as [[[[[P' s'] G'] f'] inc]|]; [exact (chainFY_eq fu fc [6] P' s' G' (Some f') _)|].
  destruct (lin3c4_cchild.fastOf8D P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|]; [apply IH|]. rewrite slowStepY_eq.
  destruct (slowStep fu fc P s G (gC (S j'))) as [[[[[[a1 a2] a3] P2] s2] G2]|]; [|reflexivity]. rewrite anaSH2_eq. apply IH.
Qed.
Local Close Scope N_scope.
Definition genHeadX (fs : nat) (P : nat) (rho gbc : N) : option (N * nat * nat * nat * N) :=
  let F := FE (S P) tE in
  let k1 := jumpKX F rho gbc in
  let gcN := (gbc - usedWQH F rho k1)%N in
  if (gcN <=? 3)%N then
  let gc := N.to_nat gcN in
  match enc (phiENX (S P) (rho - k1)) with
  | Tp :: T1 :: W =>
    match lin3s_frame.psweep [3] W with
    | Some (2 :: s :: K) =>
      match canonStrideY 16 fs (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE 0 with
      | Some (kr, P0, s0) => Some (k1, gc, kr, P0, s0)
      | None => None
      end
    | _ => None
    end
  | _ => None
  end
  else None.
Lemma genHeadX_eq fs P rho gbc : genHeadX fs P rho gbc = lin3c4_cchild.genHeadD fs P rho gbc.
Proof. unfold genHeadX, lin3c4_cchild.genHeadD. cbv zeta. rewrite jumpKX_eq, usedX_eq, phiENX_eq.
  destruct (_ <=? 3)%N; [|reflexivity]. destruct (enc _) as [|[| |] [|[| |] W]]; try reflexivity.
  destruct (lin3s_frame.psweep [3] W) as [[|[|[|[|z]]] [|s K]]|]; try reflexivity. rewrite canonStrideY_eq. reflexivity. Qed.
Definition childChkHeadX (P : nat) (rho gbc : N) (hd : N * nat * nat * nat * N) : option (N * nat) :=
  let '(k1, gc, kr, P0, s0) := hd in
  if (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
      (usedWQH (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool then
  match lin3c2_coll.dsweep (VplX (S P)) tE with
  | Some (Yd, tE, c) =>
    if rts_eqb Yd (enc (phiONH2 P (2 * lin3e0_fastphi.LpF P - 2))) then
    match enc (phiENX (S P) (rho - k1)) with
    | Tp :: T1 :: W =>
      match lin3s_frame.psweep [3] W with
      | Some (2 :: s :: K) =>
        if forallb (Nat.leb 2) (s :: K) then
        match iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE with
        | Some (Y, tE, ur) =>
          if (rts_eqb Y (enc (phiONH2 P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool then
            Some ((6 * LpN P - N.of_nat ur)%N, c)
          else None
        | _ => None
        end
        else None
      | _ => None
      end
    | _ => None
    end
    else None
  | _ => None
  end
  else None.
Lemma childChkHeadX_eq P rho gbc hd : childChkHeadX P rho gbc hd = lin3c4_cchild.childChkHeadD P rho gbc hd.
Proof.
  unfold childChkHeadX, lin3c4_cchild.childChkHeadD. destruct hd as [[[[k1 gc] kr] P0] s0].
  rewrite usedX_eq, VplX_eq, phiENX_eq, !phiONH2_eq. reflexivity.
Qed.
Local Open Scope N_scope.
Definition childRunX (tries fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHeadX fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHeadX P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainGY fu fc tries (P - 1) P0 s0 G0 (anaSH2 P0 s0) 0 with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRunX_eq tries fs fu fc P rho gbc : childRunX tries fs fu fc P rho gbc = childRunTD tries fs fu fc P rho gbc.
Proof.
  unfold childRunX, childRunTD. rewrite genHeadX_eq.
  destruct (lin3c4_cchild.genHeadD fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|reflexivity].
  rewrite childChkHeadX_eq. destruct (lin3c4_cchild.childChkHeadD P rho gbc _) as [[G0 c]|]; [|reflexivity].
  rewrite anaSH2_eq, chainGY_eq. reflexivity.
Qed.
Local Close Scope N_scope.

Definition WOvX (Pb : nat) : list Sym := [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blkY Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvX_eq Pb : WOvX Pb = WOvC Pb.
Proof. unfold WOvX, WOvC. rewrite blkY_W2, lin3s10_phi.blkS_eq. reflexivity. Qed.
Definition WOvR (Pb : nat) : list run :=
  match goD (dg (blkY Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]) [] with (S1, k) :: r => (S1, (k + 7)%N) :: r | r => (S1, 7%N) :: r end.
Lemma WOvR_eq Pb : WOvR Pb = rle_cells (WOvC Pb).
Proof.
  rewrite <- WOvX_eq. unfold WOvR, WOvX. rewrite <- (app_nil_r (flat (enc _))). change (@nil run) with (rle_cells []). rewrite goD_eq.
  change (@nil run) with (rle_cells []).
  cbn [app rle_cells]. destruct (rle_cells _) as [|[[] k] r]; [reflexivity|reflexivity|]. cbn [pushc sym_eqb]. do 2 f_equal; try lia.
Qed.
Definition try_childX (tries fs fu fc : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        (3 <=? Pb)%nat)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (WOvR Pb) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match childRunX tries fs fu fc (Pb - 1) rho gbc with
        | Some (P', s', uf, inc, cE) =>
          let U := (lin3s9_uo.UoQ (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
          if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
            Some (outY (vL0 v) (inc + vn v) (phiONH2 P' s') t1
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
Lemma try_childX_eq tries fs fu fc v c : try_childX tries fs fu fc v c = try_childTD_v tries fs fu fc v c.
Proof.
  unfold try_childX, try_childTD_v.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] gbc] R1]; try reflexivity.
  rewrite WOvR_eq. destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  rewrite childRunX_eq. destruct (childRunTD tries fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity].
  rewrite outY_eq, phiONH2_eq, lin3s10_phi.phiONC_eq. reflexivity.
Qed.
