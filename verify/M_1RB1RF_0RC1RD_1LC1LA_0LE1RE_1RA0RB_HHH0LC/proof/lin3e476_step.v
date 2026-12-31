From L3 Require Import e136_to_e608_balance e206_to_e618_low.
From Coq Require Import List Arith ZArith NArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Import lin3e366_join lin3e371_drain lin3e373_return.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* What a level finds at the far end of the tape was left there by a register that had one head digit as KE. *)
Definition right_at k v := lin3e136_frz.leftBy k (lin3e136_frz.exitHead 1 k) v 0inf.
Definition jump_at ka := jumpSize ka (throughD ka (depthD ka)).
