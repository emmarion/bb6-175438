From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3i25_sizes.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation level := lin3e221_loop.level.
Definition irrBand (n res:nat) : Prop :=
 farE (exitSize n) (Pnx (upperP (level n))) (level n-4)+3<=res.
