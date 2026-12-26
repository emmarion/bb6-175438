From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma sum_shift (a g h t z:Z) :
 ((a+g-t) mod 4=3 -> h mod 4=(a-2) mod 4 ->
   z mod 4=(h+g-t) mod 4 -> z mod 4=1)%Z.
Proof. intros. lia. Qed.
