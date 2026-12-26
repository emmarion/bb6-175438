From BusyCoq Require BB62.
From L3 Require lin3d39_inst lin3e0_fastphi lin3m2_rcfg lin3m3_reent lin3s2_train lin3s4_aend lin3s9_uo.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3s10_phi lin3s10_lm lin3s12_aend lin3s13_konst.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Definition c1F13 (P : nat) : Z := 2 * Z.of_nat P + Z.of_nat (SW13 P) + 4.
Lemma c1F13_eq P : c1F13 P = lin3m2_rcfg.c1F P.
Proof. unfold c1F13, lin3m2_rcfg.c1F. rewrite SW13_eq. reflexivity. Qed.
Definition betaN13 (P : nat) : Z := c1N13 (S P) - 4 * c1N13 P + 4.
Lemma betaN13_eq P : betaN13 P = lin3d39_inst.betaN P.
Proof. unfold betaN13, c1N13, lin3d39_inst.betaN, lin3d39_inst.c1N. rewrite !SW13_eq. reflexivity. Qed.
Definition cstepN13 (P : nat) (e : Z) (H0 : N) : Z := 4 * e + Z.of_N H0 - betaN13 P.
Lemma cstepN13_eq P e H0 : cstepN13 P e H0 = lin3m3_reent.cstepN P e H0.
Proof. unfold cstepN13, lin3m3_reent.cstepN. rewrite betaN13_eq. reflexivity. Qed.
Definition reentChk13 (P : nat) (G H0 H1 : N) : option (Z * Z) :=
  let e := (Z.of_N G - lin3s9_uo.UoQ P)%Z in
  match climbChkG P (e + c1F13 P) [Z.of_N H0] (0%nat, []) with
  | Some _ =>
    let e1 := cstepN13 P e H0 in
    let u1 := lin3s9_uo.UoQ (S P) in
    let st := lin3s2_train.stepZ u1 (cAN13 (S P)) (lin3s2_train.pw2 (S P)) e1 H1 in
    if (Z.leb e1 (- TN13 (S P)) && Z.even e1 && Z.leb 0 (st + u1))%bool then Some (e, st) else None
  | None => None
  end.
Lemma reentChk13_eq P G H0 H1 : reentChk13 P G H0 H1 = lin3m3_reent.reentChk P G H0 H1.
Proof.
  unfold reentChk13, lin3m3_reent.reentChk. cbv zeta.
  rewrite climbChkG_eq, c1F13_eq, !lin3s9_uo.UoQ_eq, cstepN13_eq, cAN13_eq, TN13_eq. reflexivity.
Qed.
Local Close Scope Z_scope.
Definition try_reent_v13 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if (vn v =? 2)%N then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: (S1, a) :: (S0, H0) :: (S1, b) :: (S0, H1) :: Rt =>
      if (N.eqb a 6 && N.eqb b 6)%bool then
      match reentChk13 P G H0 H1 with
      | Some (e, st) =>
        Some (lm_out (lin3s2_train.stkR [Z.to_N (lin3m3_reent.mReN P (vDg v) e H0)] (vL0 v)) 2
                (enc (phiONC (S P) (2 * lin3e0_fastphi.LpF (S P) - 2))) t1
                (pushn S0 (Z.to_N (lin3s9_uo.UoQ (S P) + st)) Rt), 0%N)
      | None => None
      end
      else None
    | _ => None
    end
    else None
  else None.
Lemma try_reent_v13_eq v c : try_reent_v13 v c = try_reent_v v c.
Proof.
  unfold try_reent_v13, try_reent_v. cbv zeta. destruct (vn v =? 2)%N; [|reflexivity].
  destruct (_ && _)%bool; [|reflexivity].
  destruct (vR v) as [|[[] G] [|[[] a] [|[[] H0] [|[[] b] [|[[] H1] Rt]]]]]; try reflexivity.
  destruct (_ && _)%bool; [|reflexivity]. rewrite reentChk13_eq. reflexivity.
Qed.
Definition try_aend4_vF13 (v : lmv) (c : rcfg) : option (rcfg * N) :=
  if N.eqb (vn v) 2 then
    let P := vP v in
    if (vmem v && tail_eqb (vT v) t1)%bool then
    match vR v with
    | (S0, G) :: Rt =>
      let q0 := (lin3m2_rcfg.nmk Rt - 1)%nat in
      match lin3s4_aend.hcm q0 Rt with
      | Some ((S0, Gd) :: Rr) =>
        match aendChkG P ((Z.of_N G - lin3s9_uo.UoQ P) + c1F13 P)%Z q0 2 with
        | Some (wb, _, u) =>
          if (N.of_nat (4 + u) <=? Gd)%N then
            let XB := (2 :: dg wb ++ [0])%nat in
            Some (lm_out (vL0 v) (lin3m2_rcfg.nBN (vDg v) XB G q0 u) (enc XB) tE (pushn S0 (Gd - N.of_nat (4 + u)) Rr), 0%N)
          else None
        | None => None
        end
      | _ => None
      end
    | _ => None
    end
    else None
  else None.
Lemma try_aend4_vF13_eq v c : try_aend4_vF13 v c = try_aend4_vF v c.
Proof. unfold try_aend4_vF13, try_aend4_vF. rewrite c1F13_eq. reflexivity. Qed.
