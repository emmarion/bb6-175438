From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e56_memo lin3e72_ind lin3e22_stop.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition winsN (n jw : nat) : bool := winsB (lp (seqL n)) (n + 6) jw (n + 3) ((jw + 2) / 2).
Definition jwN (n : nat) : nat := if Nat.even n then (n + 7)%nat else (n + 6)%nat.
Section Seq.
Variable n : nat.
Local Notation p := (lp (seqL n)).
Lemma winsN_eq jw : winsN n jw = true -> winsB p (S n + 5) jw (S n + 2) ((jw + 2) / 2) = true.
Proof. unfold winsN. replace (S n + 5)%nat with (n + 6)%nat by lia. replace (S n + 2)%nat with (n + 3)%nat by lia. exact (fun H => H). Qed.
End Seq.
