From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3k_phi.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Local Open Scope nat_scope.
Lemma round_22 R T : roundT (enc (2 :: 2 :: R)) T = Some (T1 :: T0 :: enc R, T, 0).
Proof. reflexivity. Qed.
