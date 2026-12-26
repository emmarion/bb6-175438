From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e22_chk lin3e29_first lin3e29_chain.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition YgZ (p : nat) (K : lev) (G g : N) (gc : nat) : Z :=
  (EvES p (TsZ p K G + 2) - (Z.of_N g - 4) + Z.of_nat gc)%Z.
