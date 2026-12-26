From BusyCoq Require BB62.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_dec lin3b2_sim lin3e0_fastphi.
From Coq Require Import List Arith Lia NArith PArith Bool.
Import ListNotations.
Fixpoint parse_go7 (RR : list run) (acc : list nat) {struct RR} : option (list nat * tailT * list run) :=
  match RR with
  | (S0, a) :: R1 =>
    match R1 with
    | (S1, j) :: R2 =>
      if (a <=? dmax)%N then
        let q := (j / 3)%N in let rm := (j mod 3)%N in
        if (q =? 0)%N then
          if (j =? 2)%N then
            (if (a =? 1)%N then Some (rev_append acc [], t011, R2)
             else if (a =? 2)%N then Some (rev_append acc [], t0011, R2) else None)
          else None
        else if (q <=? qmax)%N then
          let acc' := repeat 0%nat (N.to_nat q - 1)%nat ++ N.to_nat a :: acc in
          if (rm =? 0)%N then parse_go7 R2 acc'
          else if (rm =? 1)%N then Some (rev_append acc' [], t1, R2) else Some (rev_append acc' [], t11, R2)
        else None
      else Some (rev_append acc [], tE, RR)
    | _ => Some (rev_append acc [], tE, RR)
    end
  | _ => Some (rev_append acc [], tE, RR)
  end.
Definition parse7 (RR : list run) : option (list nat * tailT) :=
  match RR with
  | (S0, a) :: R1 => if (1 <=? a)%N then
                       match parse_go7 ((S0, a - 1)%N :: R1) [] with
                       | Some (Dg, T, _) => Some (Dg, T) | None => None end
                     else None
  | _ => None
  end.
Fixpoint ofdig4 (ds : list N) : N := match ds with [] => 0%N | d :: ds' => (d + 4 * ofdig4 ds')%N end.
Fixpoint xacc (w : list ps) (acc : list N) (c : N) : list N * N :=
  match w with
  | [] => (acc, (c + 1)%N)
  | x :: w' =>
    match x with
    | pD => xacc w' (0%N :: acc) (c + 3)%N
    | pC => xacc w' (1%N :: acc) (c + 2)%N
    | pB => xacc w' (2%N :: acc) (c + 4)%N
    | pA => xacc w' (3%N :: acc) (c + 3)%N
    | pDp => (repeat 0%N (length w') ++ 0%N :: acc, (c + 1)%N)
    | pBp => (repeat 0%N (length w') ++ 2%N :: acc, (c + 2)%N)
    end
  end.
Definition rhoW (w : list ps) : N :=
  let '(ds, c) := xacc w [] 0%N in ((ofdig4 (0%N :: ds) + c - 1) / 3)%N.
Definition odd_sW (h : nat) (r : N) (P : nat) : N :=
  match h with 2 => 0%N | S O => (r + 1)%N | _ => (r + LpF P + 1)%N end.
Definition decodeW (D : list nat) (T : tailT) : option (fam * N) :=
  match D with
  | 2 :: D' =>
    match tail_lo T with
    | None =>
      match rev_append D' [] with
      | O :: RR =>
        let B := rev_append RR [] in
        if Nat.even (length B) then
          match pairs B with Some w => Some (FE (length w) T, rhoW w) | None => None end
        else match B with
             | h :: B' => match pairs B' with
                          | Some w => Some (FO (length w) T, odd_sW h (rhoW w) (length w))
                          | None => None end
             | [] => None end
      | _ => None
      end
    | Some lo =>
      match rev_append D' [] with
      | hl :: RR =>
        let B := rev_append RR [] in
        if Nat.even (length B) then
          match pairs (B ++ [hl; lo]) with Some w => Some (FVE (length w), rhoW w) | None => None end
        else match B with
             | h :: B' => match pairs (B' ++ [hl; lo]) with
                          | Some w => Some (FVO (length w), odd_sW h (rhoW w) (length w))
                          | None => None end
             | [] => None end
      | [] => None
      end
    end
  | _ => None
  end.
