From BusyCoq Require BB62.
From L3 Require lin3s4_ident lin3s4_sim.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3e0_sim7.
From Coq Require Import List NArith Bool.
Import ListNotations.
Fixpoint rshort (n : nat) (R : list run) : bool :=
  match n with
  | O => false
  | S n' => match R with
            | [] => true
            | (S0, g) :: R' => if (8 <? g)%N then true else rshort n' R'
            | _ :: R' => rshort n' R'
            end
  end.
Definition guardN : nat := 40000.
Definition guarded (f : lin3s4_sim.mac) (c : rcfg) : option (rcfg * N) :=
  match c with (_, _, _, RR) => if rshort guardN RR then f c else None end.
Lemma guarded_sound f : lin3s4_sim.MSound f -> lin3s4_sim.MSound (guarded f).
Proof.
  intros Hf c c' k. unfold guarded. destruct c as [[[q LL] s] RR].
  destruct (rshort guardN RR); [apply Hf|discriminate].
Qed.
Definition try_identG := guarded lin3s4_ident.try_ident.
Definition wordShort (c : rcfg) : bool :=
  match c with
  | (_, _, _, RR) =>
    match parse7 RR with
    | Some (Dg, T) => match strip (rle_cells (S0 :: flat (enc Dg) ++ tc T)) RR with
                      | Some Rt => rshort 64 Rt
                      | None => false
                      end
    | None => false
    end
  end.
Definition guardedW (f : lin3s4_sim.mac) (c : rcfg) : option (rcfg * N) := if wordShort c then f c else None.
Lemma guardedW_sound f : lin3s4_sim.MSound f -> lin3s4_sim.MSound (guardedW f).
Proof. intros Hf c c' k. unfold guardedW. destruct (wordShort c); [apply Hf|discriminate]. Qed.
