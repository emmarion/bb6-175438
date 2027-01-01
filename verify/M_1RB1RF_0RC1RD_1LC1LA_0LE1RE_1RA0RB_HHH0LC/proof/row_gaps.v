(* The gaps of a row as a tape and as a stack. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
From L3 Require price_register.
From L3 Require Import register_size.
Import ListNotations.
Local Open Scope N_scope.
Definition mZ (h : nat) : Z := (p4 (S h))%Z.
Lemma mZ_pos h : (0 < mZ h)%Z.
Proof. exact (four_pos (S h)). Qed.
Fixpoint trailR (Gs : list N) (rr : side) : side :=
  match Gs with
  | [] => rr
  | G2 :: Gs' => [S1]^^6 *> [S0]^^(N.to_nat G2) *> trailR Gs' rr
  end.
Definition btoks (Bs : list N) : list nat := flat_map (fun X => [2%nat; N.to_nat X]) Bs.
Definition gz (G2 : N) : Z := (Z.of_N G2 - 4)%Z.
Lemma btoks_app A B : btoks (A ++ B) = btoks A ++ btoks B.
Proof. unfold btoks. apply flat_map_app. Qed.
