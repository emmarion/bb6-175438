From BusyCoq Require BB62.
From L3 Require lin3c4_cchild lin3e0_fastphi lin3e47_chain lin3s5_child lin3s6_kd lin3s9_child lin3s9_uo.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3s10_phi lin3s10_core lin3s10_lm lin3s7_cells lin3s7_child lin3s8_bor lin3m3_child lin3r13_tlaw lin3r14_train lin3s11_train lin3s15_child lin3s11_frame lin3s14_lmove lin3s14_rmac2 lin3s15_lift lin3s16_ctrain.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Definition trainJD (j P : nat) (G : N) (f : option fstate) : option (nat * N * N * fstate * N) :=
  match f with
  | Some (LP, xm, rho, Dv, b) =>
    if (Nat.leb 1 j && (G =? gC (S j)) && (LP =? lin3e0_fastphi.LpF P) && lin3e47_chain.trainChkND P (3 * rho - Dv) Dv b (S j) j)%bool
    then
      let '(rho', Dv') := regStateF P rho Dv b (S j) j in
      let LP' := lin3e0_fastphi.LpF (P + j) in
      Some ((P + j)%nat, sOf xm LP' rho', gC (S j - j), (LP', xm, rho', Dv', pDp), gS2C (S j) j + Dv - Dv' - bD b)
    else None
  | None => None
  end.
Lemma trainJD_eq j P G f : trainJD j P G f = trainJ j P G f.
Proof. unfold trainJD, trainJ. destruct f as [[[[[LP xm] rho] Dv] b]|]; [|reflexivity]. rewrite lin3e47_chain.trainChkND_eq. reflexivity. Qed.
Fixpoint chainGTD (fu fc tries j : nat) (P : nat) (s G : N) (f : option fstate) (acc : N) {struct j}
  : option ((nat * N * nat) * N) :=
  match j with
  | O => lin3s9_child.chainF8A fu fc P s G f [6] acc
  | S j' =>
    let try := (Nat.ltb 0 tries && sizeOK j f)%bool in
    match (if try then trainJD j P G f else None) with
    | Some (P', s', G', f', inc) => chainG fu fc 0 P' s' G' (Some f') (acc + inc)
    | None =>
      let t' := if try then Nat.pred tries else tries in
      let H := gC (S j') in
      match lin3c4_cchild.fastOf8D P f G with
      | Some (k1, (LP2, xm, rho2, D2, b2)) =>
        chainGTD fu fc t' j' (S P) (sOf xm LP2 rho2) H (Some (LP2, xm, rho2, D2, b2)) (acc + 3 * k1)
      | None =>
        match slowStep fu fc P s G H with
        | Some (st, G') =>
          let '(_, _, _, P2, s2) := st in chainGTD fu fc t' j' P2 s2 G' (anaS P2 s2) (acc + stepIncN st)
        | None => None
        end
      end
    end
  end.
Lemma chainGTD_eq fu fc j : forall tries P s G f acc, chainGTD fu fc tries j P s G f acc = chainGT fu fc tries j P s G f acc.
Proof.
  induction j as [|j' IH]; intros tries P s G f acc; [reflexivity|].
  cbn [chainGTD chainGT]. cbv zeta. rewrite trainJD_eq, lin3c4_cchild.fastOf8D_eq.
  destruct (if (Nat.ltb 0 tries && sizeOK (S j') f)%bool then trainJ (S j') P G f else None) as [[[[[P' s'] G'] f'] inc]|]; [reflexivity|].
  destruct (fastOf8 P f G) as [[k1 [[[[LP2 xm] rho2] D2] b2]]|]; [apply IH|].
  destruct (slowStep fu fc P s G (gC (S j'))) as [[st G2]|]; [|reflexivity].
  destruct st as [[[[a1 a2] a3] P2] s2]. apply IH.
Qed.
Definition childRunTD (tries fs fu fc : nat) (P : nat) (rho gbc : N) : option (nat * N * nat * N * nat) :=
  match lin3c4_cchild.genHeadD fs P rho gbc with
  | Some (k1, gc, kr, P0, s0) =>
    match lin3c4_cchild.childChkHeadD P rho gbc (k1, gc, kr, P0, s0) with
    | Some (G0, c) =>
      match chainGTD fu fc tries (P - 1) P0 s0 G0 (anaS P0 s0) 0 with
      | Some ((P', s', uf), i) => Some (P', s', uf, (i + 3 * N.of_nat kr + 3 + 3 * k1)%N, c)
      | None => None
      end
    | None => None
    end
  | None => None
  end.
Lemma childRunTD_eq tries fs fu fc P rho gbc : childRunTD tries fs fu fc P rho gbc = childRunT tries fs fu fc P rho gbc.
Proof.
  unfold childRunTD, childRunT. rewrite lin3c4_cchild.genHeadD_eq.
  destruct (lin3s5_child.genHead fs P rho gbc) as [[[[[k1 gc] kr] P0] s0]|]; [|reflexivity].
  rewrite lin3c4_cchild.childChkHeadD_eq.
  destruct (lin3s5_child.childChkHead P rho gbc (k1, gc, kr, P0, s0)) as [[G0 c]|]; [|reflexivity].
  rewrite chainGTD_eq. reflexivity.
Qed.
Local Close Scope N_scope.
Definition try_childTD_v (tries fs fu fc : nat) (v : lmv) (c : rcfg) : option (rcfg * N) :=
  match vdec v with
  | Some (FE Pb T', rho) =>
    if (tail_eqb (vT v) tE && tail_eqb T' tE && list_nat_eqb (vDg v) (fst (phiv (vphi v) (FE Pb T') rho)) &&
        (3 <=? Pb)%nat)%bool then
    match vR v with
    | (S0, gbc) :: R1 =>
      match strip (rle_cells (WOvC Pb)) R1 with
      | Some ((S0, Gr) :: Rt) =>
        match childRunTD tries fs fu fc (Pb - 1) rho gbc with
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
Lemma try_childTD_v_eq tries fs fu fc v c : try_childTD_v tries fs fu fc v c = try_childTF_v tries fs fu fc v c.
Proof.
  unfold try_childTD_v, try_childTF_v.
  destruct (vdec v) as [[[Pb T'|P T'|P|P] rho]|]; try reflexivity.
  destruct (_ && _ && _ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] gbc] R1]; try reflexivity.
  destruct (strip (rle_cells (WOvC Pb)) R1) as [[|[[] Gr] Rt]|]; try reflexivity.
  rewrite childRunTD_eq. reflexivity.
Qed.
Definition childLRD (tries : nat) : lsmac :=
  liftLR (try_childTD_v tries lin3s5_child.fuS lin3s5_child.fuU lin3s5_child.fuC) childG.
Lemma childLRD_eq tries x : childLRD tries x = childLRT tries x.
Proof.
  unfold childLRD, childLRT, liftLR. destruct x as [[c Z] ZL]. destruct c as [[[q LL] s] RR].
  destruct (len2 LL); [|reflexivity]. destruct (mklmvS (q, LL, s, RR)) as [v|]; [|reflexivity].
  destruct (childG v); [|reflexivity]. rewrite try_childTD_v_eq. reflexivity.
Qed.
Theorem childLRD_sound tries : LSound (childLRD tries).
Proof. intros x y k H. rewrite childLRD_eq in H. exact (childLRT_sound tries x y k H). Qed.
