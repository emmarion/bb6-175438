From BusyCoq Require BB62.
From L3 Require lin3e1b_fastphi2 lin3m3_ovf lin3s6_kd lin3s9_fresh.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3d25_window lin3d31_child lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7 lin3m3_child lin3s5_child lin3s7_cells lin3s7_child lin3s8_bor.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope N_scope.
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
Fixpoint chainF8A (fu fc : nat) (P : nat) (s G : N) (f : option fstate) (Hs : list N) (acc : N) {struct Hs}
  : option ((nat * N * nat) * N) :=
  match Hs with
  | H :: Hs' =>
    match fastOf8 P f G with
    | Some (k1, (LP2, xm, rho2, D2, b2)) =>
      chainF8A fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs' (acc + 3 * k1)
    | None =>
      match slowStep fu fc P s G H with
      | Some (st, G') =>
        let '(_, _, _, P2, s2) := st in chainF8A fu fc P2 s2 G' (anaS P2 s2) Hs' (acc + stepIncN st)
      | None => None
      end
    end
  | [] =>
    match finalStep fu fc P s G with
    | Some (fin, r) => Some (r, acc + stepIncN fin)
    | None => None
    end
  end.
Lemma chainF8A_eq fu fc Hs : forall P s G f acc,
  chainF8A fu fc P s G f Hs acc =
  match chainF8 fu fc P s G f Hs with Some (r, i) => Some (r, acc + i) | None => None end.
Proof.
  induction Hs as [|H Hs IH]; intros P s G f acc; cbn [chainF8A chainF8].
  - destruct (finalStep fu fc P s G) as [[fin r]|]; reflexivity.
  - destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|].
    + rewrite IH. destruct (chainF8 fu fc (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) Hs) as [[r i]|];
        [f_equal; f_equal; lia | reflexivity].
    + destruct (slowStep fu fc P s G H) as [[st G']|]; [|reflexivity].
      destruct st as [[[[k1 gc] k2] P2] s2]. rewrite IH.
      destruct (chainF8 fu fc P2 s2 G' (anaS P2 s2) Hs) as [[r i]|]; [f_equal; f_equal; lia | reflexivity].
Qed.
Definition childRun9 (fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match genHead fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match childChkHead P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainF8A fu fc P0 s0 G0 (anaS P0 s0) (gapsC (P - 1) ++ [6%N]) 0 with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRun9_eq fs fu fc P rho gbc : childRun9 fs fu fc P rho gbc = childRun8 fs fu fc P rho gbc.
Proof.
  unfold childRun9, childRun8. destruct (genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|reflexivity].
  destruct (childChkHead P rho gbc (k1, gc, kr, P0, s0)) as [[G0 c]|]; [|reflexivity].
  rewrite chainF8A_eq, gapsC_eq, <- gapsF_eq.
  destruct (chainF8 fu fc P0 s0 G0 (anaS P0 s0) (gapsF (P - 1) ++ [6%N])) as [[[[P' s'] uf] i]|]; [|reflexivity].
  rewrite N.add_0_l. reflexivity.
Qed.
Local Close Scope N_scope.
Definition try_child10F (fs fu fc : nat) (c : rcfg) : option (rcfg * N) :=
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
            match strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1 with
            | Some ((S0, Gr) :: Rt) =>
              match childRun9 fs fu fc (Pb - 1) rho gbc with
              | Some (P', s', uf, inc, cE) =>
                let U := (UoN (Pb - 1) + lin3s6_kd.KdC (Pb - 1) + Z.of_nat uf)%Z in
                if (Z.leb 0 U && Z.leb (Z.of_nat cE + U) (Z.of_N Gr))%bool then
                  Some (lm_out L0 (inc + n) (enc (phiON P' s')) t1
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
Lemma try_child10F_eq fs fu fc c : try_child10F fs fu fc c = lin3s6_kd.try_child9F fs fu fc c.
Proof.
  unfold try_child10F, lin3s6_kd.try_child9F. destruct c as [[[q0 LL] sy] RR]. destruct q0, sy; try reflexivity.
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity].
  destruct (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) as [[|[[] gbc] R1]|]; try reflexivity.
  destruct (strip (rle_cells (lin3m3_ovf.WOvN Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  rewrite childRun9_eq. reflexivity.
Qed.
Definition try_child10 (c : rcfg) : option (rcfg * N) := try_child10F lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC c.
Theorem try_child10_sound c c' k : try_child10 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. unfold try_child10. rewrite try_child10F_eq. exact (lin3s6_kd.try_child9F_sound _ _ _ c c' k). Qed.
