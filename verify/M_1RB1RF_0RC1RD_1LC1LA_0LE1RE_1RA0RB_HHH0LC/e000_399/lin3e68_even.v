From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e55_aoff lin3e55_off.
From Coq Require Import List NArith ZArith Bool Lia.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition YzE (q M : nat) (h T0 : Z) (g : N) : Z := (EvEo q M h T0 - (Z.of_N g - 4) + 2)%Z.
Definition YzF (M q : nat) (G g : N) : Z := (YF M q G g + 2)%Z.
