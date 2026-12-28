From L3 Require Import e556_to_i44_tape.
(* The exit front of a row whose date x went deep: on a strip deepFront, as a whole train trainFront. *)
Definition deepFront (x:nat) : lin3f27_link.front := match Nat.modulo x 4 with 2 => lin3f27_link.F1 | _ => lin3f27_link.FV end.
Definition trainFront (x:nat) : lin3f27_link.front := match Nat.modulo x 4 with 2 => lin3f27_link.FV | _ => lin3f27_link.F1 end.
