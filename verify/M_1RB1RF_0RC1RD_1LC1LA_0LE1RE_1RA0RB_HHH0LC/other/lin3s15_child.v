From BusyCoq Require BB62.
From L3 Require lin3d31_child lin3s5_child lin3s6_kd lin3s9_child lin3s9_fresh lin3s9_uo.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_core lin3s10_lm lin3s7_cells lin3s7_child lin3s8_bor lin3m3_child lin3s14_ltape lin3s14_lmove.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition gC (j : nat) : N := N.shiftl 1 (N.of_nat (2 * j + 3)) - 2.
Lemma gapsC_S j : lin3s9_child.gapsC (S j) = gC (S j) :: lin3s9_child.gapsC j.
Proof.
  rewrite !lin3s9_child.gapsC_eq. unfold lin3d31_child.gapsN.
  rewrite seq_S, rev_app_distr. cbn [rev app map]. unfold gC.
  rewrite lin3s9_fresh.shiftl_LpN. replace (1 + j)%nat with (S j) by lia. f_equal. lia.
Qed.
Fixpoint chainG (fu fc : nat) (j : nat) (P : nat) (s G : N) (f : option fstate) (acc : N) {struct j}
  : option ((nat * N * nat) * N) :=
  match j with
  | O => lin3s9_child.chainF8A fu fc P s G f [6] acc
  | S j' =>
    let H := gC (S j') in
    match fastOf8 P f G with
    | Some (k1, (LP2, xm, rho2, D2, b2)) =>
      chainG fu fc j' (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) (acc + 3 * k1)
    | None =>
      match slowStep fu fc P s G H with
      | Some (st, G') =>
        let '(_, _, _, P2, s2) := st in chainG fu fc j' P2 s2 G' (anaS P2 s2) (acc + stepIncN st)
      | None => None
      end
    end
  end.
Theorem chainG_eq fu fc j : forall P s G f acc,
  chainG fu fc j P s G f acc = lin3s9_child.chainF8A fu fc P s G f (lin3s9_child.gapsC j ++ [6]) acc.
Proof.
  induction j as [|j IH]; intros P s G f acc; [reflexivity|].
  rewrite gapsC_S. cbn [chainG app lin3s9_child.chainF8A].
  destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|]; [apply IH|].
  destruct (slowStep fu fc P s G (gC (S j))) as [[st G']|]; [|reflexivity].
  destruct st as [[[[k1 gc] k2] P2] s2]. apply IH.
Qed.
Definition childRun16 (fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match lin3s5_child.genHead fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match lin3s5_child.childChkHead P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainG fu fc (P - 1) P0 s0 G0 (anaS P0 s0) 0 with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Theorem childRun16_eq fs fu fc P rho gbc : childRun16 fs fu fc P rho gbc = lin3s9_child.childRun9 fs fu fc P rho gbc.
Proof.
  unfold childRun16, lin3s9_child.childRun9.
  destruct (lin3s5_child.genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|reflexivity].
  destruct (lin3s5_child.childChkHead P rho gbc (k1, gc, kr, P0, s0)) as [[G0 c]|]; [|reflexivity].
  rewrite chainG_eq. reflexivity.
Qed.
Local Close Scope N_scope.
Definition try_child16F_v (fs fu fc : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        (3 <=? Pb)%nat)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (rle_cells (WOvC Pb)) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match childRun16 fs fu fc (Pb - 1) rho gbc with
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
Theorem try_child16F_v_eq fs fu fc v c : try_child16F_v fs fu fc v c = try_child10F_v fs fu fc v c.
Proof.
  unfold try_child16F_v, try_child10F_v.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] gbc] R1]; try reflexivity.
  destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  rewrite childRun16_eq. reflexivity.
Qed.
Lemma lm_out_appL L0 n Xw T R2 Y : lm_out (L0 ++ Y) n Xw T R2 = appL (lm_out L0 n Xw T R2) Y.
Proof. reflexivity. Qed.
Theorem child16_appL fs fu fc v c c2 X :
  try_child16F_v fs fu fc (setL0 v (vL0 v ++ X)) c2 = option_map (appLk X) (try_child16F_v fs fu fc v c).
Proof.
  unfold try_child16F_v, setL0. cbn [vn vL0 vDg vT vR vX vdec vphi vP vmem].
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] gbc] R1]; try reflexivity.
  destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  destruct (childRun16 fs fu fc (Pb - 1) rho gbc) as [[[[[P' s'] uf] inc] cE]|]; [|reflexivity]. cbv zeta.
  destruct (_ && _)%bool; reflexivity.
Qed.
