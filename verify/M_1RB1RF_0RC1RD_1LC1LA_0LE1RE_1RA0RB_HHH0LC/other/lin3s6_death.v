From BusyCoq Require BB62.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3b2_rle lin3b2_sim lin3k_phi lin3b1_jump lin3e0_sim7 lin3s2_train lin3t_round lin3d25_window.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Definition death_quick (c : rcfg) : bool :=
  match c with
  | (C, LL, S1, RR) =>
    match left_split LL with
    | Some (n, L0) =>
      match parse7 RR with
      | Some (Dg, T) =>
        let P := memP Dg in
        match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
        | Some ((S0, G) :: Rt) => negb (Z.leb (Z.shiftl 1 (Z.of_nat (2 * P))) (Z.of_N G - UoN P))
        | _ => true
        end
      | None => true
      end
    | None => true
    end
  | _ => true
  end.
