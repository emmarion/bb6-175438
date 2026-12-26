From BusyCoq Require BB62.
From L3 Require lin3c1_cfast lin3c4_cdiv lin3c9_glue lin3d23_casc lin3e0_fastphi lin3e1b_fastphi2 lin3m3_ovf lin3s4_traing lin3s6_kd lin3s_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3m3_child lin3s5_child lin3c2_coll lin3d31_child lin3s7_cells lin3s7_child lin3s8_bor.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
From L3 Require Import lin3c1_cfast2.
Definition fastOf8D (P : nat) (f : option fstate) (G : N) : option (N * fstate) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    match lin3c4_cdiv.fastStep8D P rho Dv b G with
    | Some (k1, rho2, D2) => Some (k1, ((4 * LP + 1)%N, xm, rho2, D2, pDp))
    | None => None
    end
  | None => None
  end.
Lemma fastOf8D_eq P f G : fastOf8D P f G = fastOf8 P f G.
Proof.
  unfold fastOf8D, fastOf8. destruct f as [[[[[LP xm] rho] Dv] b]|]; [|reflexivity].
  rewrite lin3c4_cdiv.fastStep8D_eq. reflexivity.
Qed.
Fixpoint chainF8A (fu fc : nat) (P : nat) (s G : N) (f : option fstate) (Hs : list N) (ia : N) {struct Hs}
  : option ((nat * N * nat) * N) :=
  match Hs with
  | H :: Hs' =>
    match fastOf8D P f G with
    | Some (k1, (LP2, xm, rho2, D2, b2)) =>
      chainF8A fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs' (ia + 3 * k1)%N
    | None =>
      match slowStep fu fc P s G H with
      | Some (st, G') =>
        let '(_, _, _, P2, s2) := st in
        chainF8A fu fc P2 s2 G' (anaS P2 s2) Hs' (ia + stepIncN st)%N
      | None => None
      end
    end
  | [] =>
    match finalStep fu fc P s G with
    | Some (fin, r) => Some (r, (ia + stepIncN fin)%N)
    | None => None
    end
  end.
Lemma chainF8A_eq fu fc Hs : forall P s G f ia,
  chainF8A fu fc P s G f Hs ia =
  match chainF8 fu fc P s G f Hs with Some (r, i) => Some (r, (ia + i)%N) | None => None end.
Proof.
  induction Hs as [|H Hs IH]; intros P s G f ia; cbn [chainF8A chainF8].
  - destruct (finalStep fu fc P s G) as [[fin r]|]; reflexivity.
  - rewrite fastOf8D_eq.
    destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|].
    + rewrite IH. destruct (chainF8 fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs) as [[r i]|];
        [|reflexivity]. f_equal. f_equal. lia.
    + destruct (slowStep fu fc P s G H) as [[st G']|]; [|reflexivity].
      destruct st as [[[[a b] c] P2] s2]. rewrite IH.
      destruct (chainF8 fu fc P2 s2 G' (anaS P2 s2) Hs) as [[r i]|]; [|reflexivity]. f_equal. f_equal. lia.
Qed.
Fixpoint upLS (k : nat) (A : N) (acc : list N) : list N :=
  match k with
  | O => acc
  | S k' => let A' := N.succ_double (N.succ_double A) in upLS k' A' (N.double A' :: acc)
  end.
Definition gapsFS (q : nat) : list N := upLS q 3%N [].
Lemma upLS_eq k : forall A Lj acc, A = (3 * Lj)%N -> upLS k A acc = upL k Lj acc.
Proof.
  induction k as [|k IH]; intros A Lj acc HA; [reflexivity|]. cbn [upLS upL]. cbv zeta.
  assert (E : N.succ_double (N.succ_double A) = (3 * (4 * Lj + 1))%N)
    by (rewrite !N.succ_double_spec; lia).
  rewrite E. replace (N.double (3 * (4 * Lj + 1)))%N with (6 * (4 * Lj + 1))%N by (rewrite N.double_spec; lia).
  apply IH. reflexivity.
Qed.
Lemma gapsFS_eq q : gapsFS q = gapsF q.
Proof. unfold gapsFS, gapsF. apply upLS_eq. reflexivity. Qed.
Lemma blkW2_fast P rho : lin3e1b_fastphi2.blkW2 P rho = blkFast P rho.
Proof. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
Lemma phiENW2_phiEN P rho : lin3e1b_fastphi2.phiENW2 P rho = phiEN P rho.
Proof. unfold lin3e1b_fastphi2.phiENW2, phiEN. rewrite blkW2_fast. reflexivity. Qed.
Definition VplN2 (Pb : nat) : list rt :=
  enc (dg (lin3e1b_fastphi2.blkW2 Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat]).
Lemma VplN2_eq Pb : VplN2 Pb = VplN Pb.
Proof. unfold VplN2, VplN. rewrite blkW2_fast. reflexivity. Qed.
Definition genHeadD (fs : nat) (P : nat) (rho gbc : N) : option (N * nat * nat * nat * N) :=
  let F := FE (S P) tE in
  let k1 := jumpKW F rho gbc in
  let gcN := (gbc - usedW F rho k1)%N in
  if (gcN <=? 3)%N then
  let gc := N.to_nat gcN in
  match enc (lin3e1b_fastphi2.phiENW2 (S P) (rho - k1)) with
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
Lemma genHeadD_eq fs P rho gbc : genHeadD fs P rho gbc = genHead fs P rho gbc.
Proof. unfold genHeadD, genHead. rewrite phiENW2_phiEN. reflexivity. Qed.
Definition childChkHeadD (P : nat) (rho gbc : N) (hd : N * nat * nat * nat * N) : option (N * nat) :=
  let '(k1, gc, kr, P0, s0) := hd in
  if (Nat.leb 2 P && (k1 <=? rho)%N && (rho <=? LpN (S P) - 1)%N && Nat.leb gc 3 &&
      (usedW (FE (S P) tE) rho k1 + N.of_nat gc =? gbc)%N)%bool then
  match lin3c2_coll.dsweep (VplN2 (S P)) tE with
  | Some (Yd, tE, c) =>
    if rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) then
    match enc (lin3e1b_fastphi2.phiENW2 (S P) (rho - k1)) with
    | Tp :: T1 :: W =>
      match lin3s_frame.psweep [3] W with
      | Some (2 :: s :: K) =>
        if forallb (Nat.leb 2) (s :: K) then
        match iterC kr (lin3d23_casc.wfold (lin3c9_glue.c7toks (keyE gc) s ++ K) [Tp]) tE with
        | Some (Y, tE, ur) =>
          if (rts_eqb Y (enc (lin3e1b_fastphi2.phiONW2 P0 s0)) && (N.of_nat ur <=? 6 * LpN P)%N)%bool then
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
Lemma childChkHeadD_eq P rho gbc hd : childChkHeadD P rho gbc hd = childChkHead P rho gbc hd.
Proof.
  unfold childChkHeadD, childChkHead. destruct hd as [[[[k1 gc] kr] P0] s0].
  rewrite lin3s4_traing.usedW_eq, VplN2_eq, phiENW2_phiEN, (phiONW2_phiON P0 s0). reflexivity.
Qed.
Definition childRun8D (fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHeadD fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHeadD P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainF8A fu fc P0 s0 G0 (anaS P0 s0) (gapsFS (P - 1) ++ [6%N]) 0%N with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRun8D_eq fs fu fc P rho gbc : childRun8D fs fu fc P rho gbc = childRun8 fs fu fc P rho gbc.
Proof.
  unfold childRun8D, childRun8. rewrite genHeadD_eq.
  destruct (genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|reflexivity].
  rewrite childChkHeadD_eq.
  destruct (childChkHead P rho gbc (k1, gc, kr, P0, s0)) as [[G0 c]|]; [|reflexivity].
  rewrite gapsFS_eq, chainF8A_eq.
  destruct (chainF8 fu fc P0 s0 G0 (anaS P0 s0) (gapsF (P - 1) ++ [6%N])) as [[[[P' s'] uf] i]|]; reflexivity.
Qed.
Definition try_child9FD (fs fu fc : nat) (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match decodeW Dg T with
        | Some (FE Pb T', rho) =>
          if (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
              Nat.leb 3 Pb)%bool then
          match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
          | Some ((S0, gbc) :: R1) =>
            match strip (rle_cells (WOvN2 Pb)) R1 with
            | Some ((S0, Gr) :: Rt) =>
              match childRun8D fs fu fc (Pb - 1) rho gbc with
              | Some (P', s', uf, inc, cE) =>
                let U := (lin3c1_cfast.UoN2 (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
                if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
                  Some (lm_out L0 (inc + n) (enc (lin3e1b_fastphi2.phiONW2 P' s')) t1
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
        end
      | None => None
      end
    | None => None
    end
  | _ => None
  end.
Lemma try_child9FD_eq fs fu fc c : try_child9FD fs fu fc c = lin3s6_kd.try_child9F fs fu fc c.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity. cbn [try_child9FD lin3s6_kd.try_child9F].
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try reflexivity.
  destruct (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) && Nat.leb 3 Pb)%bool;
    [|reflexivity].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|[[] gbc] R1]|]; try reflexivity.
  rewrite WOvN2_eq.
  destruct (strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  rewrite childRun8D_eq.
  destruct (childRun8 fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity].
  rewrite lin3c1_cfast.UoN2_eq, phiONW2_phiON. reflexivity.
Qed.
Definition try_child9D (c : rcfg) : option (rcfg * N) := try_child9FD fuS fuU fuC c.
