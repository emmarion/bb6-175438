From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump.
From Coq Require Import List Arith Lia NArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Definition pair_of (hi lo : nat) : option ps :=
  match hi, lo with
  | 1, 0 => Some pA | 1, 1 => Some pB | 1, 2 => Some pBp
  | 0, 0 => Some pC | 0, 1 => Some pD | 0, 2 => Some pDp | _, _ => None
  end.
Fixpoint pairs (D : list nat) : option (list ps) :=
  match D with
  | [] => Some []
  | a :: b :: D' => match pair_of a b, pairs D' with Some x, Some w => Some (x :: w) | _, _ => None end
  | _ => None
  end.
Fixpoint rho_rev (w : list ps) : N * N :=
  match w with
  | [] => (0%N, 1%N)
  | x :: w' =>
      let '(r, l) := rho_rev w' in
      let r' := (match x with
                | pDp => 0 | pD => 1 + r | pC => l + 1 + r | pBp => 2 * l + 1
                | pB => 2 * l + 2 + r | pA => 3 * l + 2 + r end)%N in
      (r', 4 * l + 1)%N
  end.
Definition rho_of (w : list ps) : N * N := rho_rev w.
Definition tail_lo (T : tailT) : option nat :=
  match T with t11 => Some 0 | t011 => Some 1 | t0011 => Some 2 | _ => None end.
Definition odd_s (h : nat) (r l : N) : N := match h with 2 => 0%N | 1 => (r + 1)%N | _ => (r + l + 1)%N end.
Definition decode (D : list nat) (T : tailT) : option (fam * N) :=
  match D with
  | 2 :: D' =>
    match tail_lo T with
    | None =>
      match rev D' with
      | 0 :: RR =>
        let B := rev RR in
        if Nat.even (length B) then
          match pairs B with Some w => Some (FE (length w) T, fst (rho_of w)) | None => None end
        else match B with
             | h :: B' => match pairs B' with
                          | Some w => let '(r, l) := rho_of w in Some (FO (length w) T, odd_s h r l)
                          | None => None end
             | [] => None end
      | _ => None
      end
    | Some lo =>
      match rev D' with
      | hl :: RR =>
        let B := rev RR in
        if Nat.even (length B) then
          match pairs (B ++ [hl; lo]) with Some w => Some (FVE (length w), fst (rho_of w)) | None => None end
        else match B with
             | h :: B' => match pairs (B' ++ [hl; lo]) with
                          | Some w => let '(r, l) := rho_of w in Some (FVO (length w), odd_s h r l)
                          | None => None end
             | [] => None end
      | [] => None
      end
    end
  | _ => None
  end.
