(* lin3ya0_width: THE NUMBER WIDTH OF THE LEVEL CHECKERS, an argument carried by a class (stage lin3ya0; replaces lin3xr8_width).  By hand.
   wB = bits kept in the bases, prices and products of the number tests (1024 in lin3w48_pow).  A comparison may shift by wB+1376 bits (2400 in the old tests).
   A power with exponent p is computed at (bits of p)+128 bits, whatever wB is.  Soundness asks nothing of wB, not even that it is positive. *)
From Coq Require Import ZArith.
Class Width := mkW { wB : Z }.
Definition w1024 : Width := {| wB:=1024%Z |}.
Definition W (w:Z) : Width := mkW w.
(* rewrite with ok : q .. = .. as long as q stands in the goal (a failing last `rewrite ?ok` would convert the two bodies) *)
Ltac swap q ok := repeat match goal with |- context [q] => rewrite ok end.
