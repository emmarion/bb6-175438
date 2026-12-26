From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_any.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma Ew_4 w : exists z, Ew w = (4 * z)%Z.
Proof.
  induction w as [|x v [z IH]]; [exists 0%Z; reflexivity|]. cbn [Ew]. rewrite p4S, IH.
  exists (edg x * 4 ^ Z.of_nat (length v) + z)%Z. ring.
Qed.
