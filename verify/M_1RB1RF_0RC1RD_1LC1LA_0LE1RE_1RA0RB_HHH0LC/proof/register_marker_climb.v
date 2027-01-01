(* The first contact with a marker at one blank, and the round after it that changes the end of the word. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List NArith ZArith Lia.
From L3 Require register_climb register_round.
Import register_climb register_round.
Local Open Scope nat_scope.
Lemma pk_ge n : 13 <= pk n.
Proof. destruct n; cbn [pk]; [lia|]. pose proof (Lp_pos n). lia. Qed.
