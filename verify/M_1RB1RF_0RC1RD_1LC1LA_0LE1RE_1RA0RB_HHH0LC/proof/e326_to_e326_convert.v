(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk e210_to_e690_price e83_to_e105_model e89_to_e493_accept e89_to_e701_range.
From L3 Require lin3e108_l1s.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e326_tokens.
Import lin3b2_rle lin3e221_blocks lin3e212_merge lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s.
Theorem truncated_walk ka a n Gx R l :
 let i:=(a-2)%nat in
 (1<=n)%nat -> valOKh ka i (n+1) -> capK ka<=tokJ ka i (n+1) ->
 TrL ka a n Gx [] R l (walkS l (blocks ka i n) (Gx+2)%N (den R 0inf)).
Proof.
 intros i N V C. split;[exact N|]. split;[exact V|]. split;[exact C|].
 unfold walkS. replace (N.to_nat (Gx+2)) with (S (S (N.to_nat Gx))) by lia. reflexivity.
Qed.
End lin3e326_tokens.
