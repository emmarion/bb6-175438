From BusyCoq Require BB62.
From L3 Require lin3e0_fastphi lin3e1b_fastphi2 lin3m3_ovf lin3s4_traing lin3s5_vdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_fast lin3e0_sim7.
From Coq Require Import List Arith Lia ZArith NArith Bool.
Import ListNotations.
Definition WOvN2 (Pb : nat) : list Sym :=
  [S1;S1;S1;S1;S1;S1;S1] ++
  flat (enc (dg (lin3e1b_fastphi2.blkW2 Pb (lin3e0_fastphi.LpF Pb - 1)) ++ [0%nat])).
Lemma WOvN2_eq Pb : WOvN2 Pb = lin3m3_ovf.WOvN Pb.
Proof. unfold WOvN2, lin3m3_ovf.WOvN. rewrite lin3e1b_fastphi2.blkW2_eq, lin3e0_fastphi.blkW_fast. reflexivity. Qed.
Lemma phiONW2_phiON P s : lin3e1b_fastphi2.phiONW2 P s = phiON P s.
Proof.
  unfold lin3e1b_fastphi2.phiONW2, phiON. rewrite !lin3e1b_fastphi2.blkW2_eq, !lin3e0_fastphi.blkW_fast,
    !lin3e0_fastphi.LpF_eq. reflexivity.
Qed.
Definition usedOv2 (Pb : nat) (rho : N) : N :=
  (lin3s5_vdesc.usedWQ (FE Pb tE) rho rho + N.of_nat (lin3m3_ovf.cOvN Pb))%N.
Lemma usedOv2_eq Pb rho : usedOv2 Pb rho = lin3m3_ovf.usedOv Pb rho.
Proof. unfold usedOv2, lin3m3_ovf.usedOv. rewrite lin3s5_vdesc.usedWQ_eq, lin3s4_traing.usedW_eq. reflexivity. Qed.
Definition try_bcovf2 (c : rcfg) : option (rcfg * N) :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        match decodeW Dg T with
        | Some (FE Pb T', rho) =>
          if (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
              N.ltb rho (lin3e0_fastphi.LpF Pb))%bool then
          match lin3m3_ovf.blankfix (strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR) (usedOv2 Pb rho) with
          | Some ((S0, G0) :: Rt) =>
            let u := usedOv2 Pb rho in
            if (u <=? G0)%N then
              Some ((C, L0, S1, (S0, 5 + 3 * rho + n)%N :: rle_cells (WOvN2 Pb) ++ pushn S0 (G0 - u) Rt), 0%N)
            else None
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
Lemma try_bcovf2_eq c : try_bcovf2 c = lin3m3_ovf.try_bcovf c.
Proof.
  destruct c as [[[q LL] s] RR]. destruct q, s; try reflexivity. cbn [try_bcovf2 lin3m3_ovf.try_bcovf].
  destruct (left_split LL) as [[n L0]|]; [|reflexivity].
  destruct (parse7 RR) as [[Dg T]|]; [|reflexivity].
  destruct (decodeW Dg T) as [[[Pb T'|Pb T'|Pb|Pb] rho]|]; try reflexivity.
  destruct (tail_eqb T tE && tail_eqb T' tE && list_nat_eqb Dg (lin3e1b_fastphi2.phiENW2 Pb rho) &&
            N.ltb rho (lin3e0_fastphi.LpF Pb))%bool; [|reflexivity].
  rewrite usedOv2_eq, WOvN2_eq. reflexivity.
Qed.
Theorem try_bcovf2_sound c c' k : try_bcovf2 c = Some (c', k) -> LB (denote c) (denote c') k.
Proof. rewrite try_bcovf2_eq. apply lin3m3_ovf.try_bcovf_sound. Qed.
