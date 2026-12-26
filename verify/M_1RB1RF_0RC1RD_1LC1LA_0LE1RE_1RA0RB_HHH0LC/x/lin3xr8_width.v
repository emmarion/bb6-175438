(* lin3xr8_width: the base width of the number tests, a parameter carried by a class.
   wB = number of bits kept in the bases, prices and products of the tests (1024 in lin3w48_pow).  A comparison may shift by wB+1376 bits (2400 in lin3w48_c_w11_tests).
   Unchanged and not a parameter: a power with exponent p is computed at (bits of p)+128 bits (lin3w48_pow.expW); the level caps 10^6 and 2^30.
   Soundness needs no lower bound on wB, not even a positive one. *)
From Coq Require Import ZArith.
Class Width := mkW { wB : Z }.
Definition old : Width := {| wB:=1024%Z |}.
(* rewrite with ok : q .. = .. as long as q stands in the goal *)
Ltac swap q ok := repeat match goal with |- context [q] => rewrite ok end.
