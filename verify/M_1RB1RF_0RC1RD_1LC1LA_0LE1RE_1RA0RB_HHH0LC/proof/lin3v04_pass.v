From L3 Require Import e134_to_i06_rear.
(* the state behind the older word: on side b=true with head digit 1, on the other with 0 *)
From Coq Require Import ZArith.
From L3 Require lin3e93_sweep.
Import lin3e93_sweep lin3e714_reserve.
Definition mergedR Y (b:bool) q c :=
 if b then margin 9 Y KV 1 q c else margin 9 Y K1 0 q c.
