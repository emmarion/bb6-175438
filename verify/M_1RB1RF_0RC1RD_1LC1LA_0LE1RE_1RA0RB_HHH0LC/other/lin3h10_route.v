From Coq Require Import Bool List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e227_relay lin3h05_origin.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Notation lineT ka J := (balanceAt ka (17+8*J) (2+2*J)) (only parsing).
Lemma lineT_point n J : lineT (level n) J=balanceAt (level n) (indexO true J) (countO true J).
Proof. reflexivity. Qed.
Local Opaque roomAtO.
