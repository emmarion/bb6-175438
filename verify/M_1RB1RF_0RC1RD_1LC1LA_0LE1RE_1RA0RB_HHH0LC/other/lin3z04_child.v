From BusyCoq Require BB62.
From L3 Require lin3c4_cchild lin3c9_glue lin3d23_casc lin3e0_fastphi lin3e1b_fastphi2 lin3s5_absorb lin3s5_vdesc lin3s6_kd lin3s9_uo lin3s_frame.
From Coq Require Import Lia.
From BusyCoq Require Import ES_v3.
From L3 Require Import lin3s5_child lin3c2_coll lin3d31_child.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_core lin3s10_lm lin3s7_child lin3m3_child lin3c7_child lin3z04_blk lin3z04_h2 lin3z04_fin.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Definition phiENX (P : nat) (rho : N) : list nat := (2 :: dg (blkX P rho) ++ [0])%nat.
Lemma phiENX_eq P rho : phiENX P rho = lin3e1b_fastphi2.phiENW2 P rho.
Proof. unfold phiENX, lin3e1b_fastphi2.phiENW2. rewrite blkX_eq. reflexivity. Qed.
Lemma phiONH2_eq P s : phiONH2 P s = lin3e1b_fastphi2.phiONW2 P s.
Proof. unfold phiONH2, lin3e1b_fastphi2.phiONW2. rewrite !blkX_eq. exact eq_refl. Qed.
Definition VplX (Pb : nat) : list rt := enc (dg (blkX Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]).
Lemma VplX_eq Pb : VplX Pb = lin3c4_cchild.VplN2 Pb.
Proof. unfold VplX, lin3c4_cchild.VplN2. rewrite blkX_eq. reflexivity. Qed.
Lemma usedX_eq F s k : usedWQH F s k = usedW F s k.
Proof. rewrite usedWQH_eq. apply lin3s5_vdesc.usedWQ_eq. Qed.
Lemma anaSH2_eq P s : anaSH2 P s = anaS P s.
Proof. unfold anaSH2, lin3s7_child.anaS. cbv zeta. rewrite !blkX_eq. exact eq_refl. Qed.
Fixpoint bsearchX (fuel : nat) (F : fam) (s G lo hi : N) : N :=
  match fuel with
  | O => lo
  | S f =>
    if (hi <=? lo)%N then lo else
    let mid := ((lo + hi + 1) / 2)%N in
    if (usedWQH F s mid <=? G)%N then bsearchX f F s G mid hi else bsearchX f F s G lo (mid - 1)
  end.
Lemma bsearchX_eq F s G : forall fuel lo hi, bsearchX fuel F s G lo hi = bsearchW fuel F s G lo hi.
Proof. induction fuel as [|f IH]; intros lo hi; [reflexivity|]. cbn [bsearchX bsearchW]. cbv zeta. rewrite usedX_eq, !IH. reflexivity. Qed.
Definition jumpKX (F : fam) (s G : N) : N :=
  let c0 := N.of_nat (lin3s5_absorb.cellsQ (phiFNH2 F s)) in
  let hi := N.min s ((G + c0) / 3) in
  let lo := (hi - (2 * c0 + 8))%N in
  if N.leb (usedWQH F s lo) G then bsearchX (2 * N.to_nat (N.size (hi - lo)) + 4) F s G lo hi
  else bsearchX (2 * N.to_nat (N.size s) + 4) F s G 0 s.
Lemma jumpKX_eq F s G : jumpKX F s G = jumpKW F s G.
Proof. unfold jumpKX, jumpKW. cbv zeta. rewrite lin3s5_absorb.cellsQ_eq, phiFNH2_eq, usedX_eq, !bsearchX_eq. reflexivity. Qed.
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
      match canonStride 16 fs (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE 0 with
      | Some (kr, P0, s0) => Some (k1, gc, kr, P0, s0)
      | None => None
      end
    | _ => None
    end
  | _ => None
  end
  else None.
Lemma genHeadX_eq fs P rho gbc : genHeadX fs P rho gbc = lin3c4_cchild.genHeadD fs P rho gbc.
Proof. unfold genHeadX, lin3c4_cchild.genHeadD. cbv zeta. rewrite jumpKX_eq, usedX_eq, phiENX_eq. reflexivity. Qed.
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
      match chainGTD fu fc tries (P - 1) P0 s0 G0 (anaSH2 P0 s0) 0 with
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
  rewrite anaSH2_eq. reflexivity.
Qed.
Local Close Scope N_scope.
Definition WOvX (Pb : nat) : list Sym := [S1;S1;S1;S1;S1;S1;S1] ++ flat (enc (dg (blkX Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvX_eq Pb : WOvX Pb = WOvC Pb.
Proof. unfold WOvX, WOvC. rewrite blkX_eq, lin3s10_phi.blkS_eq. reflexivity. Qed.
Definition try_childX (tries fs fu fc : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        (3 <=? Pb)%nat)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (rle_cells (WOvX Pb)) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match childRunX tries fs fu fc (Pb - 1) rho gbc with
        | Some (P', s', uf, inc, cE) =>
          let U := (lin3s9_uo.UoQ (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
          if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
            Some (lm_out (vL0 v) (inc + vn v) (enc (phiONH2 P' s')) t1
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
  rewrite WOvX_eq. destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  rewrite childRunX_eq. destruct (childRunTD tries fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity].
  rewrite phiONH2_eq, lin3s10_phi.phiONC_eq. reflexivity.
Qed.
